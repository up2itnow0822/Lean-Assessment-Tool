"""Remove proof-bearing declarations and nested proof regions before any rule runs."""

from __future__ import annotations

from bisect import bisect_left, bisect_right

from .lexer import CLOSE, OPEN, lex
from .model import Program, Semantic, Source, Span, Token, Unit, contains, merge_spans
from .syntax import (
    ACTIONS,
    COMMANDS,
    META,
    PROGRAM_KINDS,
    PROOF_KINDS,
    TYPES,
    VALUES,
    Command,
    Scope,
    commands,
    outer_indices,
)

RELATIONS = {"=", "≠", "≤", "≥", "<", ">", "∈", "∉", "⊆", "∧", "∨", "↔", "∣", "∼", "≃ₚ"}
PROPS = {
    "True",
    "False",
    "Nonempty",
    "And",
    "Or",
    "Not",
    "Iff",
    "Exists",
    "Eq",
    "HEq",
    "Ne",
    "∀",
    "∃",
    "¬",
    "Fact",
    "Subsingleton",
    "FunLike.Injective",
    "Function.Injective",
    "Function.Surjective",
    "Function.Bijective",
    "IsEmpty",
    "Decidable.isTrue",
}
PROOF_VALUES = {"rfl", "trivial", "True.intro", "Eq.refl", "False.elim?", "And.intro"}
DATA = {
    "Nat",
    "Int",
    "String",
    "Char",
    "Bool",
    "Float",
    "Unit",
    "List",
    "Array",
    "Option",
    "Fin",
    "IO",
    "EIO",
    "Except",
    "Decidable",
    "Inhabited",
    "Type",
    "Prop",
    "Sort",
    "UInt64",
}
HINTS = {"decreasing_by", "termination_by", "termination_by?", "monotonicity_by"}


def proposition(tokens: list[Token], props: set[str]) -> bool:
    if not tokens:
        return False
    outer = [tokens[i].value for i in outer_indices(tokens)]
    if outer[-1:] == ["Prop"]:
        return False
    # A function returning a proposition is a proof only if its codomain is a proof type.
    last_arrow = max((i for i, v in enumerate(outer) if v in {"→", "->"}), default=-1)
    tail = outer[last_arrow + 1 :]
    if not tail or tail[0] in DATA:
        return bool(RELATIONS.intersection(tail))
    return tail[0] in props or bool(RELATIONS.intersection(tail))


def _prop_binders(tokens: list[Token]) -> set[str]:
    result: set[str] = set()
    for i, t in enumerate(tokens):
        if t.value == "Prop" and i >= 2 and tokens[i - 1].value == ":":
            j = i - 2
            while j >= 0 and tokens[j].kind == "ident":
                result.add(tokens[j].value)
                j -= 1
    return result


def _semantic_declaration(sem: Semantic, cmd: Command, body: int) -> bool | None:
    i = bisect_left(sem.declarations, (cmd.tokens[0].start, False))
    if i >= len(sem.declarations):
        return None
    pos, is_proof = sem.declarations[i]
    if pos <= cmd.tokens[body - 1].end:
        return is_proof
    return None


def _is_proof(cmd: Command, typ: list[Token], body: int, props: set[str]) -> bool:
    if cmd.kind in PROOF_KINDS:
        return True
    if cmd.kind in TYPES:
        return bool(typ and typ[-1].value == "Prop")
    if cmd.kind not in VALUES:
        return False
    if proposition(typ, props | _prop_binders(cmd.tokens[:body])):
        return True
    if not typ and body < len(cmd.tokens):
        rhs = cmd.tokens[body:]
        if rhs[0].value in PROOF_VALUES:
            return True
        if cmd.kind == "example" and rhs[0].value == "by":
            return True
    return False


def _end(tokens: list[Token], i: int, *, local: bool = False) -> int:
    """Exclusive token boundary of an indented term or local hypothesis."""
    base = tokens[i]
    depth = 0
    indent = base.column
    if not local and i + 1 < len(tokens) and tokens[i + 1].line > base.line:
        indent = tokens[i + 1].column - 1
    for j in range(i + 1, len(tokens)):
        t = tokens[j]
        if not depth:
            if t.value in CLOSE or t.value == "," or (local and t.value == ";"):
                return j
            if t.line > base.line and t.column <= indent:
                return j
        depth += int(t.value in OPEN) - int(t.value in CLOSE)
    return len(tokens)


def _local_proof(tokens: list[Token], i: int, end: int, props: set[str]) -> bool:
    stop = min(end, i + 100)
    values = [t.value for t in tokens[i + 1 : stop]]
    if ":=" not in values:
        return tokens[i].value == "suffices"
    k = values.index(":=")
    if ":" in values[:k]:
        return proposition(tokens[i + 2 + values.index(":") : i + 1 + k], props)
    rhs = values[k + 1 :]
    return bool(rhs) and (
        rhs[0] in PROOF_VALUES or (tokens[i].value != "let" and rhs[0] in {"by", "sorry", "admit"})
    )


def _semantic_terms(sem: Semantic, tokens: list[Token]) -> list[Span]:
    first, end = tokens[0].start, tokens[-1].end
    a = bisect_right(sem.terms, first, key=lambda span: span[1])
    b = bisect_left(sem.terms, end, key=lambda span: span[0])
    return [(s, e) for s, e in sem.terms[a:b] if first <= s and e <= end]


def _hint_end(tokens: list[Token], i: int) -> int:
    for j in range(i + 1, len(tokens)):
        if tokens[j].line > tokens[i].line and tokens[j].column <= tokens[i].column:
            return j
        if tokens[j].value in CLOSE and tokens[j].line == tokens[i].line:
            return _end(tokens, i)
    return len(tokens)


def _nested(program: Program, cmd: Command, body: int, props: set[str]) -> list[Span]:
    tokens, sem = cmd.tokens, program.semantic
    native = _semantic_terms(sem, tokens)
    spans = native.copy()
    i = 0
    while i < len(tokens):
        t = tokens[i]
        j = i + 1
        if t.value in HINTS:
            j = _hint_end(tokens, i)
        elif t.value in {"have", "suffices", "let"}:
            end = _end(tokens, i, local=True)
            if not _local_proof(tokens, i, end, props):
                i += 1
                continue
            j = end + int(end < len(tokens) and tokens[end].value == ";")
        elif t.value == "by" and i != body and t.start not in sem.data_tactics:
            if contains(native, t.start):
                i += 1
                continue
            j = _end(tokens, i)
            program.uncertain += 1
        else:
            i += 1
            continue
        spans.append((t.start, tokens[j - 1].end))
        i = j
    return merge_spans(spans)


def _project(program: Program, cmd: Command, scope: Scope, props: set[str]) -> None:
    typ, body = cmd.signature()
    if cmd.kind in ACTIONS | META:
        body = cmd.head + 1
    semantic = _semantic_declaration(program.semantic, cmd, body)
    proof = _is_proof(cmd, typ, body, props) if semantic is None else semantic
    if cmd.kind in PROOF_KINDS or proof:
        program.proofs.append((cmd.tokens[0].start, cmd.tokens[-1].end))
        return
    if typ and typ[-1].value == "Prop":
        props.update((scope.name(cmd), cmd.local_name()))
    spans = _nested(program, cmd, body, props)
    projected = [t for t in cmd.tokens if not contains(spans, t.start)]
    if not projected:
        return
    projected_body = sum(not contains(spans, t.start) for t in cmd.tokens[:body])
    program.embedded.extend(spans)
    program.units.append(
        Unit(
            cmd.kind,
            cmd.keyword,
            scope.name(cmd),
            projected,
            projected_body,
            scope.exposed(cmd),
            cmd.documented,
            bool(typ),
            spans,
            semantic is not None,
        )
    )


def _imports(cmd: Command, program: Program) -> None:
    form = " ".join(sorted(cmd.modifiers))
    if cmd.rest and cmd.rest[0].value == "all":
        form += " all"
    for t in cmd.rest:
        if t.kind == "ident" and t.value != "all":
            program.imports.append(t)
            program.import_forms[t.start] = form


def project(source: Source, semantic: Semantic | None = None) -> Program:
    lexed = lex(source)
    program = Program(source, semantic=semantic or Semantic())
    scope, props = Scope(), set(PROPS)
    documentation = []
    for cmd in commands(lexed):
        scope.update(cmd)
        if cmd.kind in PROGRAM_KINDS or cmd.kind in PROOF_KINDS:
            _project(program, cmd, scope, props)
        elif cmd.kind == "import":
            _imports(cmd, program)
        elif cmd.kind == "variable":
            props.update(_prop_binders(cmd.rest))
        elif cmd.kind == "#doc":
            program.unknown.append(cmd.keyword.line)
            documentation.append((cmd.keyword.start, len(source.text)))
        elif cmd.kind not in COMMANDS and not cmd.kind.startswith("#"):
            program.unknown.append(cmd.keyword.line)
    ignored = merge_spans(program.proofs + program.embedded + documentation)
    program.errors = [(i, m) for i, m in lexed.errors if not contains(ignored, i)]
    return program

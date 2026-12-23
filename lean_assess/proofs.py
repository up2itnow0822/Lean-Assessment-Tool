"""Remove proof-bearing declarations and nested proof regions before any rule runs."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterable, Iterator

from .catalog import declaration_index, module_key
from .lexer import lex
from .literals import LiteralScope
from .model import Program, Semantic, Source, Span, Token, Unit, contains, merge_spans
from .names import ImportIndex
from .nested import Nested
from .prop_types import PropNames, proof_value
from .records import inferred_proof_record, register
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
)
from .type_terms import is_predicate_type


def _semantic_declaration(sem: Semantic, cmd: Command, body: int) -> bool | None:
    i = bisect_left(sem.declarations, (cmd.tokens[0].start, False))
    if i >= len(sem.declarations):
        return None
    pos, is_proof = sem.declarations[i]
    if pos <= cmd.tokens[body - 1].end:
        return is_proof
    return None


def _is_proof(cmd: Command, typ: list[Token], body: int, props: PropNames) -> bool:
    if cmd.kind in PROOF_KINDS:
        return True
    if cmd.kind in TYPES:
        return is_predicate_type(typ)
    if cmd.kind not in VALUES:
        return False
    if props.proposition(typ, props.binders(cmd.tokens[:body])):
        return True
    if not typ and body < len(cmd.tokens):
        rhs = cmd.tokens[body:]
        if proof_value(rhs):
            return True
        if cmd.kind == "example" and rhs[0].value == "by":
            return True
    return False


def _lines(src: Source, tokens: list[Token], spans: list[Span]) -> int:
    """Merge lines separated only by line breaks inside an erased proof."""
    previous = 0
    skipped = j = count = 0
    for t in tokens:
        while j < len(spans) and spans[j][1] <= t.start:
            a, b = spans[j]
            skipped += src.at(b)[0] - src.at(a)[0]
            j += 1
        line = t.line - skipped
        if line != previous:
            count += 1
            previous = line
    return count


def _project(program: Program, cmd: Command, scope: Scope, props: PropNames) -> Unit | None:
    typ, body = cmd.signature()
    if cmd.kind in ACTIONS | META:
        body = cmd.head + 1
    semantic = _semantic_declaration(program.semantic, cmd, body)
    inferred = inferred_proof_record(cmd, typ, body, props)
    proof = inferred or _is_proof(cmd, typ, body, props) if semantic is None else semantic
    if cmd.local_name():
        props.register(cmd, scope, typ, body, proof_record=inferred)
    if cmd.kind in PROOF_KINDS or proof:
        program.proofs.append((cmd.tokens[0].start, cmd.tokens[-1].end))
        return None
    nested = Nested(program, cmd.tokens, body, props)
    if cmd.kind in {"structure", "class"}:
        register(nested, scope.name(cmd))
    spans = nested.regions(typ)
    projected = [t for t in cmd.tokens if not contains(spans, t.start)]
    if not projected:
        return None
    projected_body = sum(not contains(spans, t.start) for t in cmd.tokens[:body])
    program.embedded.extend(spans)
    return Unit(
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
        _lines(program.source, projected, spans),
    )


def _imports(cmd: Command, program: Program, props: PropNames) -> None:
    form = " ".join(sorted(cmd.modifiers))
    if cmd.rest and cmd.rest[0].value == "all":
        form += " all"
    for t in cmd.rest:
        if t.kind == "ident" and t.value != "all":
            program.imports.append(t)
            props.import_module(module_key(t.value))
            program.import_forms[t.start] = form


def _record(
    program: Program, cmd: Command, scope: Scope, props: PropNames, literals: LiteralScope
) -> None:
    unit = _project(program, cmd, scope, props)
    if unit is not None:
        if not program.semantic.version:
            literals.record(unit, cmd, scope)
        program.units.append(unit)


def project_sources(
    sources: Iterable[Source], source_roots: tuple[str, ...] = ()
) -> Iterator[Program]:
    """Keep normalized input text stable across both passes. Release each file as it is used."""
    texts = {}
    for source in sources:
        if source.path in texts:
            raise ValueError("Input paths must be unique")
        texts[source.path] = source.text
    index = declaration_index(texts, source_roots) if len(texts) > 1 else {}
    for path in sorted(texts):
        yield project(Source(path, texts.pop(path)), index=index)


def project(
    source: Source, semantic: Semantic | None = None, *, index: ImportIndex | None = None
) -> Program:
    lexed = lex(source)
    program = Program(source, semantic=semantic or Semantic())
    scope, props = Scope(), PropNames(index=index or {})
    literals = LiteralScope()
    documentation = []
    for cmd in commands(lexed):
        scope.update(cmd)
        props.update(cmd, scope)
        if cmd.kind in PROGRAM_KINDS | PROOF_KINDS:
            _record(program, cmd, scope, props, literals)
        elif cmd.kind in {"variable", "variable?", "namespace", "end", "open", "attribute"}:
            literals.directive(cmd, scope)
        elif cmd.kind == "import":
            _imports(cmd, program, props)
        elif cmd.kind == "#doc":
            program.unknown.append(cmd.keyword.line)
            documentation.append((cmd.keyword.start, len(source.text)))
        elif cmd.kind not in COMMANDS and not cmd.kind.startswith("#"):
            program.unknown.append(cmd.keyword.line)
    ignored = merge_spans(program.proofs + program.embedded + documentation)
    program.errors = [(i, m) for i, m in lexed.errors if not contains(ignored, i)]
    return program

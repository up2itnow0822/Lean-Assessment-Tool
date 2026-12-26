"""Remove proof-bearing declarations and nested proof regions before any rule runs."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterable, Iterator
from dataclasses import replace

from .catalog import Catalog, module_key
from .cslib_syntax import register as register_syntax
from .expression_scopes import (
    constructor_arguments,
    expression_bindings,
    record_arguments,
    signature_proofs,
)
from .identifiers import canonical, parent_name
from .lexer import lex
from .literals import LiteralScope
from .local_terms import proof_value
from .model import Lexed, Program, Semantic, Source, Span, Token, Unit, contains, merge_spans
from .names import Parameters, Registration
from .nested import Nested
from .parameters import complete_binders
from .prop_types import PropNames
from .records import describe_record
from .show_terms import shown_proof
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
    if not typ:
        return False
    return props.proposition(typ, props.binders(cmd.tokens[:body]))


def _inferred_proof(cmd: Command, nested: Nested) -> bool:
    """Classify the complete unannotated result only after indexing its helpers."""
    first, end = nested.body, nested.result_end
    if first >= end:
        return False
    scope, rhs = nested.implementation.opened_value(cmd.tokens[first:end])
    local = nested.local_types.binders
    return (
        proof_value(rhs, scope, local)
        or scope.proof_alias(rhs, local)
        or shown_proof(rhs, scope, local)
        or (cmd.kind == "example" and rhs[0].value == "by")
        or nested.local_types.returned_proof(first, end)
    )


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


def _without_proofs(tokens: list[Token], body: int, spans: list[Span]) -> tuple[list[Token], int]:
    """Project the header and body together, adjusting the body's token offset."""
    if not spans:
        return tokens, body
    retained = [t for t in tokens if not contains(spans, t.start)]
    if body == len(tokens):
        return retained, len(retained)
    offset = bisect_left(retained, tokens[body].start, key=lambda t: t.start)
    return retained, offset


def _nested(
    program: Program,
    cmd: Command,
    sig: Registration,
    scope: Scope,
    props: PropNames,
    inputs: Parameters,
) -> Nested:
    # Binder defaults and the declared return type retain signature visibility
    # even when an implementation can see additional private names.
    body = sig.body
    implementation = props
    if props.exporting and not scope.exported_body(cmd):
        implementation = replace(props, exporting=False)
    if cmd.local_name() and body < len(cmd.tokens):
        # Only the body can see the declaration under construction.
        name = canonical(scope.name(cmd))
        short = name[len(parent_name(name)) :].removeprefix(".")
        names = {name, "_root_." + name, canonical(cmd.local_name()), short}
        implementation = replace(implementation, recursive=dict.fromkeys(names, inputs))
    # The result type can bind names of its own. They are not parameters
    # of the expression implementing the function.
    header = cmd.header(sig.typ, body) if cmd.kind in VALUES else cmd.tokens[:body]
    binders = props.binders(header, evidence=cmd.kind in VALUES)
    start = cmd.parameters_start
    if cmd.kind in VALUES:
        complete_binders(props, header[start:], binders)
    return Nested(
        program,
        cmd.tokens,
        body,
        props,
        implementation,
        binders,
        parameters_start=start,
        parameters_end=len(header),
        field_types=sig.record.field_types,
    )


def _project_body(
    program: Program,
    cmd: Command,
    scope: Scope,
    props: PropNames,
    sig: Registration,
    *,
    infer: bool,
) -> tuple[list[Token], int, list[Span], Registration]:
    """Use the written signature for recursion, then publish the program's inputs."""
    inputs = props.inputs(cmd, scope, sig.typ, sig.body, [], set())
    nested = _nested(program, cmd, sig, scope, props, inputs)
    if infer and not sig.typ and cmd.kind in VALUES and _inferred_proof(cmd, nested):
        return [], 0, [], replace(sig, witness=True)
    for start, end, evidence in sig.record.defaults:
        nested.argument(start, end, evidence)
    if cmd.kind in VALUES:
        signature_proofs(nested, sig.typ)
        expression_bindings(nested)
    elif sig.record.constructors:
        constructor_arguments(nested, sig.record)
    elif cmd.kind in TYPES:
        record_arguments(nested, sig.record, canonical(scope.name(cmd)))
    spans = nested.regions(sig.typ, sig.record)
    projected, body = _without_proofs(cmd.tokens, sig.body, spans)
    if props.variables:
        # An operation inside an excluded proof must not shift later calls.
        inputs = props.inputs(cmd, scope, sig.typ, sig.body, projected[body:], nested.captured)
    return projected, body, spans, replace(sig, inputs=inputs)


def _project(program: Program, cmd: Command, scope: Scope, props: PropNames) -> Unit | None:
    typ, body = cmd.signature()
    # The bracketed binders of a unification hint introduce real parameters
    # for the constraints after `where`. Other macros use arbitrary syntax.
    if cmd.kind in ACTIONS | META and cmd.kind != "unif_hint":
        body = cmd.head + 1
    semantic = _semantic_declaration(program.semantic, cmd, body)
    proof = _is_proof(cmd, typ, body, props) if semantic is None else semantic
    record = describe_record(cmd, scope, typ, body, props)
    excluded = cmd.kind in PROOF_KINDS or proof or (semantic is None and record.inferred)
    sig = Registration(typ, body, record, (), witness=proof and cmd.kind not in TYPES)
    projected, projected_body, spans = [], 0, []
    if not excluded:
        projected, projected_body, spans, sig = _project_body(
            program, cmd, scope, props, sig, infer=semantic is None
        )
        excluded = sig.witness
    # An instance called C.T must not shadow the class T in its own type.
    if cmd.local_name():
        props.register(cmd, scope, sig)
    register_syntax(props, cmd, scope, typ, body, props.proposition)
    if excluded:
        program.proofs.append((cmd.tokens[0].start, cmd.tokens[-1].end))
        return None
    if not projected:
        return None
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
        name_token=cmd.name_token(),
        mutual=scope.mutual,
    )


def _imports(cmd: Command, program: Program, props: PropNames) -> None:
    t = cmd.imported
    if t is None:
        program.unknown.append(cmd.keyword.line)
        return
    form = " ".join(sorted(cmd.modifiers))
    if cmd.imports_all:
        form += " all"
    program.imports.append(t)
    previous = props.imported.internal
    props.import_module(module_key(t.value), "public" in cmd.modifiers, cmd.imports_all)
    added = props.imported.internal & ~previous
    for namespace, syntax in props.index.notation(added):
        props.notation.include(namespace, syntax)
    program.import_forms[t.start] = form


def _guard(program: Program, cmd: Command, props: PropNames) -> None:
    """An executable assertion has a location and data expression, but no program size."""
    sem = program.semantic
    tokens = cmd.tokens[cmd.head :]
    if sem.version:
        end = sem.guards.get(cmd.keyword.start)
        if end is None:
            return
        tokens = tokens[: bisect_left(tokens, end, key=lambda token: token.start)]
    spans = Nested(program, tokens, 1, props, props).regions([])
    projected, body = _without_proofs(tokens, 1, spans)
    program.embedded.extend(spans)
    program.guards.append(
        Unit(
            "#guard",
            cmd.keyword,
            "#guard",
            projected,
            body,
            excluded=spans,
            semantic=bool(sem.version),
        )
    )


def _record(
    program: Program, cmd: Command, scope: Scope, props: PropNames, literals: LiteralScope
) -> None:
    name = canonical(cmd.local_name())
    if parent_name(name) and not name.startswith("_root_."):
        # Lean enters a relative declaration's namespace. An absolute
        # name only changes the declared name and keeps the lexical scope.
        namespace = parent_name(scope.name(cmd))
        props = replace(props, namespace=namespace + "." if namespace else "")
    unit = _project(program, cmd, scope, props)
    if unit is not None:
        if not program.semantic.version:
            literals.record(unit, cmd, scope)
        program.units.append(unit)


def project_sources(
    sources: Iterable[Source], source_roots: tuple[str, ...] = ()
) -> Iterator[Program]:
    """Read each definition once in dependency order, except in invalid import cycles."""
    texts = {}
    for source in sources:
        if source.path in texts:
            raise ValueError("Input paths must be unique")
        texts[source.path] = source.text
    if len(texts) < 2 or not any("import" in s for s in texts.values()):
        for path in sorted(texts):
            yield project(Source(path, texts.pop(path)))
        return
    catalog = Catalog(texts, source_roots)
    for group in catalog.groups():
        if len(group) > 1:
            _cycle_names(texts, catalog, group)
        for path in sorted(group):
            props = PropNames(index=catalog.index)
            program = project(Source(path, texts.pop(path)), props=props)
            if len(group) == 1:
                catalog.publish(path, props.names, group)
            yield program


def _cycle_names(texts: dict[str, str], catalog: Catalog, group: set[str]) -> None:
    """Keep direct evidence in a cycle without choosing an arbitrary order of inference."""
    pending = {}
    for path in sorted(group):
        props = PropNames(index=catalog.index)
        project(Source(path, texts[path]), props=props)
        pending[path] = props.names
    for path, names in pending.items():
        catalog.publish(path, names, group)


def _scope(program: Program, lexed: Lexed) -> None:
    if not lexed.errors and not lexed.documents:
        return
    excluded = merge_spans(program.proofs + program.embedded)
    if lexed.documents:
        program.documents = lexed.documents
        # A document term in a theorem or quoted syntax adds no program scope.
        program.unknown.extend(
            t.line for t in lexed.tokens if t.kind == "doc_term" and not contains(excluded, t.start)
        )
        program.unknown.sort()
    program.errors = [(i, m) for i, m in lexed.errors if not contains(excluded, i)]


def project(
    source: Source,
    semantic: Semantic | None = None,
    *,
    props: PropNames | None = None,
) -> Program:
    program = Program(source, semantic=semantic or Semantic())
    lexed = lex(source, program.semantic.guards)
    scope, props = Scope(), props or PropNames()
    literals = LiteralScope()
    for cmd in commands(lexed, program.semantic.guards):
        scope.update(cmd)
        props.update(cmd, scope)
        props.notation.mark_punctuation(cmd.tokens)
        if cmd.kind in PROGRAM_KINDS | PROOF_KINDS:
            _record(program, cmd, scope, props, literals)
        elif cmd.kind == "#guard":
            _guard(program, cmd, props)
        elif cmd.kind in {"variable", "variable?", "namespace", "end", "open", "attribute"}:
            if cmd.kind == "attribute":
                register_syntax(props, cmd, scope, [], 0, props.proposition)
            literals.directive(cmd, scope)
        elif cmd.kind == "import":
            _imports(cmd, program, props)
        elif cmd.kind in {"#doc", "#docs"} or (
            cmd.kind not in COMMANDS and not cmd.kind.startswith("#")
        ):
            program.unknown.append(cmd.keyword.line)
    props.names.syntax = props.notation.exported
    _scope(program, lexed)
    return program

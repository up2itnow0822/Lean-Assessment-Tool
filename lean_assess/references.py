"""Identify operation references before leaving the declaration's lexical scope."""

from __future__ import annotations

from .file_links import source_links
from .free_names import Captures
from .identifiers import canonical, first_component
from .model import Program, Span, Token, contains
from .names import Record
from .operations import LEAVES, PARTIAL
from .receivers import Receivers
from .records import Projection
from .recursion import RecursiveGroups
from .result_terms import ResultTerms


def _label(t: list[Token], i: int, name: str, record: Record) -> bool:
    if i in record.labels or i >= record.field_starts.get(name, len(t)):
        return True
    # In a match arm, .get! may introduce a constructor of the scrutinee.
    return (
        i >= 2
        and i + 1 < len(t)
        and t[i - 2].value == "|"
        and t[i - 1].value == "."
        and t[i + 1].value == "=>"
    )


def _candidates(
    n: Projection, program: Program, spans: list[Span], record: Record
) -> dict[int, str]:
    """Limit lookup to operation spellings, explicit renames and compiler hits."""
    selected = n.props.opened.selections()
    for start in n.open_terms:
        selected.update(n.scope_at(start).opened.selections())
    candidates = {}
    for i in range(n.body, len(n.tokens)):
        t = n.tokens[i]
        if t.kind != "ident" or i in n.open_labels:
            continue
        native = program.semantic.references.get((t.start, t.end))
        if native is not None:
            if native and not contains(spans, t.start):
                program.operations[t.start] = native
            continue
        name = canonical(t.value)
        if name.rpartition(".")[2] not in LEAVES and name not in selected:
            continue
        if not _label(n.tokens, i, name, record) and not contains(spans, t.start):
            candidates[i] = name
    return candidates


def _fields(
    body: ResultTerms, typ: list[Token], candidates: dict[int, str], program: Program
) -> None:
    """Resolve typed fields before deciding whether an accessor is partial."""
    n = body.source
    names = {i: name for i, name in candidates.items() if name.rpartition(".")[2] in PARTIAL}
    if not names:
        return
    receivers = Receivers(n)
    for _, i, label, receiver in receivers.grouped_receivers(n.body):
        if i not in names:
            continue
        if receiver is None:
            names[i] = label
        else:
            names.pop(i)
            candidates.pop(i)
            if operation := n.scope_at(i).field_operation(receiver, label):
                program.operations[n.tokens[i].start] = operation
    uses = _qualified(body, typ, names, candidates)
    if uses:
        for i, operation in receivers.resolve(uses, typ):
            if operation:
                program.operations[n.tokens[i].start] = operation


def _qualified(
    body: ResultTerms, typ: list[Token], names: dict[int, str], candidates: dict[int, str]
) -> dict[int, str]:
    n = body.source
    uses = {}
    for i, name in names.items():
        if first_component(name) != name:
            uses[i] = name
        elif i > 0 and n.tokens[i - 1].value == ".":
            if i == body.first + 1 and typ:
                # A leading .field can name a constructor of the declared type.
                uses[i] = canonical(typ[0].value) + "." + name
            else:
                uses[i] = name
        if i in uses:
            candidates.pop(i)
    return uses


def _body(
    n: Projection, bindings: RecursiveGroups, candidates: dict[int, str], program: Program
) -> None:
    potential: dict[int, str] = {}
    roots = set()
    known: dict[tuple[int, str], str] = {}
    for i, name in candidates.items():
        if name in n.binders:
            continue
        scope = n.scope_at(i)
        key = id(scope), name
        if key not in known:
            known[key] = scope.operation(name, n.binders)
        operation = known[key]
        if not operation:
            continue
        roots.add(first_component(name))
        potential[i] = operation
    if not potential:
        return
    for i, _ in Captures(n).free(roots, bindings):
        if operation := potential.get(i):
            program.operations[n.tokens[i].start] = operation


def _bool_return(n: Projection, typ: list[Token]) -> bool:
    if len(typ) != 1:
        return False
    name = canonical(typ[0].value)
    return name == "_root_.Bool" or (name == "Bool" and n.scope_at(n.body).bool_visible(n.binders))


def _result_constructors(body: ResultTerms, program: Program, typ: list[Token]) -> None:
    """Only the direct result inherits the declared Bool type in source mode."""
    if not body.positions or body.source.tokens[body.first].value not in {"if", "bif"}:
        return
    if not _bool_return(body.source, typ):
        return
    for token in _dotted_arms(body.tokens):
        if token.value in {"true", "false"}:
            program.operations[token.start] = "Bool." + token.value


def _dotted_arms(t: list[Token]) -> list[Token]:
    # Walk back over exactly two atomic arms. Neither an inner binding
    # nor a condition can borrow a result type from its enclosing function.
    end = len(t)
    dots = []
    for marker in ("else", "then"):
        if end < 4 or t[end - 1].kind != "ident":
            return []
        end -= 1
        if t[end - 1].value == "." and t[end - 1].end == t[end].start:
            dots.append(t[end])
            end -= 1
        end -= 1
        if t[end].value != marker:
            return []
    if any(x.value == "then" for x in t[1:end]):
        return []
    return dots


def record_operations(
    n: Projection,
    bindings: RecursiveGroups,
    program: Program,
    spans: list[Span],
    record: Record,
    typ: list[Token],
) -> None:
    body = ResultTerms(n, spans)
    source_links(body, bindings, program, typ)
    if not program.semantic.version:
        _result_constructors(body, program, typ)
    candidates = _candidates(n, program, spans, record)
    if not candidates:
        return
    _fields(body, typ, candidates, program)
    _body(n, bindings, candidates, program)

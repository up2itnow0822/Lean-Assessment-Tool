"""Identify operation references before leaving the declaration's lexical scope."""

from __future__ import annotations

from .domain_names import default_references
from .free_names import Captures
from .identifiers import canonical, first_component
from .model import Program, Span, Token, contains
from .names import Record
from .operations import ACCESSORS, LEAVES, PARTIAL
from .records import Projection
from .recursion import RecursiveGroups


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
    candidates = {}
    for i, t in enumerate(n.tokens):
        if t.kind != "ident":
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


def _accessor(operation: str, name: str) -> bool:
    """A locally bound receiver can still use a partial accessor."""
    return (operation in PARTIAL or operation in ACCESSORS) and first_component(name) != name


def _partial_projection(tokens: list[Token], i: int, name: str) -> bool:
    """Recognize a separated projection such as (compute xs).get!."""
    return name in PARTIAL and i > 0 and tokens[i - 1].value == "."


def _body(
    n: Projection, bindings: RecursiveGroups, candidates: dict[int, str], program: Program
) -> None:
    potential: dict[int, str] = {}
    roots = set()
    scope = n.scope_at(n.body)
    known: dict[str, str] = {}
    for i, name in candidates.items():
        if i < n.body:
            continue
        if _partial_projection(n.tokens, i, name):
            program.operations[n.tokens[i].start] = name
            continue
        if name in n.binders:
            continue
        if name not in known:
            known[name] = scope.operation(name, n.binders)
        operation = known[name]
        if not operation:
            continue
        if _accessor(operation, name):
            program.operations[n.tokens[i].start] = operation
        else:
            roots.add(first_component(name))
            potential[i] = operation
    if not potential:
        return
    for i, _ in Captures(n).free(roots, bindings):
        if operation := potential.get(i):
            program.operations[n.tokens[i].start] = operation


def record_operations(
    n: Projection, bindings: RecursiveGroups, program: Program, spans: list[Span], record: Record
) -> None:
    candidates = _candidates(n, program, spans, record)
    if not candidates:
        return
    if any(i < n.body for i in candidates):
        for i, _ in default_references(n.tokens[: n.body]):
            if (name := candidates.get(i)) and (operation := n.props.operation(name)):
                program.operations[n.tokens[i].start] = operation
    _body(n, bindings, candidates, program)

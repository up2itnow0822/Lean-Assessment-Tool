"""Find the value before a dot in expressions such as shelves.1[0]?.map f."""

from __future__ import annotations

from collections.abc import Iterator

from .case_fields import _introduce
from .case_terms import arms
from .case_values import introductions, pattern_value, subject
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component
from .model import Token
from .names import Declaration, Exports
from .receiver_values import grouped_owner
from .records import Projection
from .selected_values import core_value
from .sequence_literals import prefix
from .signature_terms import annotated
from .value_constraints import product_type
from .value_scope import ValueScope


def _settles_role(scope: ValueScope, value: Declaration, body: list[Token]) -> bool:
    """A proposition is a value of type Prop. Its witness is evidence."""
    if value.arity and value.arity.total:
        return False
    if value.witness:
        return len(body) == 1 and body[0].kind == "ident"
    return value.predicate or value.data_result or product_type(scope, value)


def choice_inputs(n: Projection, first: int, end: int) -> None:
    """A concrete arm can settle an untyped tactic's goal before a projection."""
    if not 0 < end - first <= 96 or n.tokens[first].value not in {"if", "bif", "match"}:
        return
    term = n.tokens[first:end]
    if not any(t.value == "by" for t in term):
        return
    scope = n.scope_at(first)
    env = n.visible_types(term, first)
    delayed = False
    roles: set[bool] = set()
    for arm in arms(term):
        body, typ = annotated(arm.result)
        if not typ and body and body[0].value == "by":
            delayed = True
            continue
        local = env | introductions(arm, scope, env)
        value = subject(scope, local, arm.result)
        if not _settles_role(scope, value, body):
            return
        roles.add(value.witness)
    if delayed and len(roles) == 1:
        n.argument(first, end, roles.pop())


def _assignment(n: Projection, first: int, end: int) -> tuple[int, int] | None:
    """A type annotation can intervene between the pattern and its initializer."""
    t = n.tokens
    close = n.pairs.get(first + 1)
    if close is None or end - first > DOMAIN_LIMIT or close + 2 >= end:
        return None
    assign = close + 1
    if t[assign].value == ":":
        assign = next((k for k in range(assign + 1, end) if t[k].value == ":="), end)
    if assign >= end or t[assign].value != ":=":
        return None
    return close, assign


def _environment(
    n: Projection, first: int, term: list[Token], previous: dict[int, Declaration]
) -> Exports:
    """Only a previous binding that is still visible can supply another pair."""
    return n.visible_types(term, first) | {
        first_component(canonical(site.value)): previous[binder]
        for site in term
        if (binder := n.local_binder(site)) is not None and binder in previous
    }


def product_bindings(
    n: Projection, first: int, end: int, previous: dict[int, Declaration]
) -> dict[int, Declaration]:
    """Bind each component of a destructured product at its own token position."""
    if not (bounds := _assignment(n, first, end)):
        return {}
    close, assign = bounds
    t = n.tokens
    typ, rhs = t[close + 2 : assign], t[assign + 1 : end]
    scope = n.scope_at(first)
    env = _environment(n, first, typ + rhs, previous)
    owner = pattern_value(scope, env, rhs, typ)
    value = core_value(scope, owner)
    if value.receiver_type.removeprefix("_root_.") != "Prod" or not value.components:
        return {}
    fields: dict[str, Declaration] = {}
    _introduce(t[first + 1 : close + 1], value, fields)
    return {
        i: item
        for i in range(first + 2, close)
        if (item := fields.get(canonical(t[i].value)))
        and (item.receiver_type or item.inputs or item.components)
    }


def _base(tokens: list[Token], openers: dict[int, int], i: int) -> int | None:
    """A grouped expression and a sequence literal each have one starting token."""
    if tokens[i].kind == "ident":
        return i
    if tokens[i].value in {")", "]"} and i in openers:
        start = openers[i]
        return start - int(bool(prefix(tokens, start)))
    return None


def _preceding(tokens: list[Token], left: int, first: int) -> bool:
    """A separated bracket starts a new argument, as does a literal after '('."""
    if left <= first or tokens[left - 1].end != tokens[left].start:
        return False
    before = tokens[left - 1]
    return before.kind in {"ident", "number"} or before.value in {")", "]", "!", "?"}


def _index(tokens: list[Token], openers: dict[int, int], i: int, first: int) -> int | None:
    if tokens[i].value in {"!", "?"} and i > first and tokens[i - 1].end == tokens[i].start:
        i -= 1
    if tokens[i].value != "]" or i not in openers:
        return None
    bracket = openers[i]
    if not prefix(tokens, bracket) and _preceding(tokens, bracket, first):
        return bracket - 1
    return None


def _start(tokens: list[Token], openers: dict[int, int], first: int, dot: int) -> int | None:
    """Walk back across adjacent indices and numeric projections, including nesting."""
    i = dot - 1
    while i >= max(first, dot - 96):
        if (
            i > first
            and tokens[i - 1].value == "."
            and (
                tokens[i].kind == "number"
                or first_component(canonical(tokens[i].value)) in {"fst", "snd"}
            )
        ):
            i -= 2
        elif (before := _index(tokens, openers, i, first)) is not None:
            i = before
        else:
            return _base(tokens, openers, i) if i < dot - 1 else None
    return None


def selected_receivers(
    n: Projection, openers: dict[int, int], first: int
) -> Iterator[tuple[int, int, str, Declaration]]:
    """A method after a lookup consumes the selected item, including its own element type."""
    tokens = n.tokens
    for dot in range(first + 1, len(tokens) - 1):
        if tokens[dot].value != "." or tokens[dot + 1].kind != "ident":
            continue
        start = _start(tokens, openers, first, dot)
        if start is None or start < first:
            continue
        # A type can introduce its own local binder with the same name
        # as a file-level value. Keep the receiver seen at this exact dot.
        owner = n.receiver_bindings.get(tokens[dot].start) or grouped_owner(n, start, dot)
        if owner:
            yield start, dot + 1, canonical(tokens[dot + 1].value), owner

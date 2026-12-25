"""Structural parts of equalities inside Lean parameter and return types."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .identifiers import canonical
from .model import Token
from .show_terms import ascribed_domain, shown_domain
from .syntax import QUANTIFIERS
from .type_arguments import partition_arguments
from .type_terms import conditional_arms, group_indices, matching_pairs, ungroup

COMPARISONS = {"=", "≠", "≍"}
RELATIONS = {"Eq", "Ne", "HEq"}
_LOGIC = {"∧", "∨", "↔", "<->", "→", "->"}


class Call(NamedTuple):
    name: str
    args: list[list[Token]]
    explicit: bool


class Equation(NamedTuple):
    terms: list[list[Token]]
    homogeneous: bool
    domain: list[Token]
    binders: tuple[list[Token], ...] = ()


def _parts(term: list[Token]) -> list[list[Token]]:
    pairs = matching_pairs(term)
    return [term[i : pairs.get(i, i) + 1] for i in group_indices(term, pairs, 0, len(term))]


def application(term: list[Token]) -> Call | None:
    """Flatten applications such as (keep price) amount, preserving argument groups."""
    parts = _parts(ungroup(term))
    while parts and parts[0][0].value == "(":
        head = ungroup(parts[0])
        if not head or len(head) == len(parts[0]):
            return None
        parts = _parts(head) + parts[1:]
    explicit = bool(parts and parts[0][0].value == "@")
    if explicit:
        parts = parts[1:]
    if not parts or parts[0][0].kind != "ident":
        return None
    return Call(canonical(parts[0][0].value), parts[1:], explicit)


def annotated(term: list[Token]) -> tuple[list[Token], list[Token]]:
    """Return the complete expression and its written type, if any."""
    if typ := ascribed_domain(term):
        bare = ungroup(term)
        return bare[: -len(typ) - 1], typ
    bare = ungroup(term)
    if typ := shown_domain(bare):
        return bare[len(typ) + 2 :], typ
    return bare, []


def _explicit(app: Call) -> Equation | None:
    name = app.name.removeprefix("_root_.")
    if name not in RELATIONS:
        return None
    named, positional = partition_arguments(app.args)
    domain = named.pop("α", None)
    if domain is None and app.explicit:
        domain = next(positional, [])
    operands = list(positional)
    if name == "HEq" and app.explicit and "β" not in named and len(operands) > 1:
        operands.pop(1)
    named.pop("β", None)
    operands.extend(named.values())
    if len(operands) != 2:
        return None
    return Equation(operands, name != "HEq", domain or [])


def _logical_parts(term: list[Token], outer: list[int]) -> Iterator[list[Token]]:
    """Keep equality operands separate from adjacent propositions."""
    start = 0
    for i in outer:
        if term[i].value in _LOGIC:
            yield term[start:i]
            start = i + 1
    if start:
        yield term[start:]


def branches(term: list[Token]) -> list[list[Token]]:
    if not term or term[0].value != "if":
        return []
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if split := conditional_arms(term, outer):
        first, last = split
        return [term[1:first], term[first + 1 : last], term[last + 1 :]]
    return []


def _direct(term: list[Token], outer: list[int]) -> Equation | None:
    for i in outer:
        if term[i].value in COMPARISONS:
            return Equation([term[:i], term[i + 1 :]], term[i].value != "≍", [])
    app = application(term)
    return _explicit(app) if app else None


def _quantified(term: list[Token], outer: list[int]) -> int | None:
    if term[0].value in QUANTIFIERS:
        return next((i for i in outer if term[i].value == ","), None)
    return None


def equations(domain: list[Token]) -> Iterator[Equation]:
    """Descend through logical combinations without splitting grouped terms."""
    pending: list[tuple[list[Token], tuple[list[Token], ...]]] = [(domain, ())]
    while pending:
        value, bindings = pending.pop()
        term = ungroup(value)
        if not term:
            continue
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        if comma := _quantified(term, outer):
            pending.append((term[comma + 1 :], (*bindings, term[1:comma])))
        elif term[0].value in {"¬", "Not"}:
            pending.append((term[1:], bindings))
        elif children := branches(term) or list(_logical_parts(term, outer)):
            pending.extend((child, bindings) for child in children)
        elif eq := _direct(term, outer):
            yield eq._replace(binders=bindings)
        elif term[0].value in {"And", "Or", "Iff"}:
            pending.extend((child, bindings) for child in _parts(term[1:]))


def pieces(term: list[Token]) -> Iterator[list[Token]]:
    """Keep calls in ordinary arithmetic, pairs and collections separate."""
    if len(term) < 2:
        return
    pairs = matching_pairs(term)
    if term[0].value in {"[", "⟨"} and pairs.get(0) == len(term) - 1:
        yield term[1:-1]
        return
    if term[0].value == "#" and term[1].value == "[":
        yield term[1:]
        return
    start = 0
    for i in group_indices(term, pairs, 0, len(term)):
        if term[i].value in {"+", "-", "*", "/", "%", "^", "++", "::", ","}:
            yield term[start:i]
            start = i + 1
    if start:
        yield term[start:]

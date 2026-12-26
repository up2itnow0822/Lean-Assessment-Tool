"""Structural parts of equalities inside Lean parameter and return types."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .application_terms import DATA_OPERATORS, atoms, pipeline, placeholder, spine, split_at
from .case_terms import Arm, arms, destructured
from .identifiers import canonical
from .model import Token
from .show_terms import ascribed_domain, shown_domain
from .syntax import QUANTIFIERS
from .type_arguments import partition_arguments
from .type_terms import (
    Binding,
    conditional_arms,
    group_indices,
    local_binding,
    matching_pairs,
    ungroup,
)

COMPARISONS = {"=", "≠", "≍"}
RELATIONS = {"Eq", "Ne", "HEq"}
_LOGIC = {"∧", "∨", "↔", "<->", "→", "->"}


class Call(NamedTuple):
    name: str
    args: list[list[Token]]
    explicit: bool


Binders = tuple[list[Token] | Arm, ...]


class Equation(NamedTuple):
    terms: list[list[Token]]
    homogeneous: bool
    domain: list[Token]
    binders: Binders = ()


def application(term: list[Token]) -> Call | None:
    """Flatten applications such as (keep price) amount, preserving argument groups."""
    term = ungroup(term)
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if any(term[i].value in {"|>", "<|", "$"} for i in outer):
        parts = pipeline(term, outer)
    else:
        parts = spine(term)
    explicit = bool(parts and parts[0][0].value == "@")
    if explicit:
        parts = parts[1:]
    if not parts or parts[0][0].kind != "ident":
        return None
    return Call(canonical(parts[0][0].value), parts[1:], explicit)


def annotated(term: list[Token]) -> tuple[list[Token], list[Token]]:
    """Return the complete expression and its written type, if any."""
    written: list[Token] = []
    while term:
        bare = ungroup(term)
        if typ := ascribed_domain(term):
            term = bare[: -len(typ) - 1]
        elif typ := shown_domain(bare):
            sep = len(typ) + 1
            # "show T by ..." starts a tactic term at by. Only from
            # is a separator that should be discarded.
            term = bare[sep + int(bare[sep].value == "from") :]
        else:
            return bare, written
        if not written or placeholder(written):
            written = typ
    return [], written


def tactic_result(term: list[Token]) -> tuple[list[Binding], list[Token]] | None:
    """Recognize a short block of local definitions ending in a single exact."""
    if not term or term[0].value != "by":
        return None
    steps = term[1:]
    bindings = []
    while binding := local_binding(steps):
        bindings.append(binding)
        steps = binding[-1]
    if not steps or steps[0].value != "exact":
        return None
    return bindings, steps[1:]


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


def _conditions(term: list[Token], bindings: Binders) -> Iterator[tuple[list[Token], Binders]]:
    if children := branches(term):
        condition = children[0]
        if len(condition) > 2 and condition[1].value == ":":
            condition = condition[2:]
        yield condition, bindings
    for arm in arms(term):
        yield arm.result, (*bindings, arm)


def _continuation(term: list[Token], bindings: Binders) -> tuple[list[Token], Binders] | None:
    if unpack := destructured(term):
        return unpack.result, (*bindings, unpack)
    if local := local_binding(term):
        return local[-1], (*bindings, term)
    return None


def equations(domain: list[Token]) -> Iterator[Equation]:
    """Descend through logical combinations without splitting grouped terms."""
    pending: list[tuple[list[Token], Binders]] = [(domain, ())]
    while pending:
        value, bindings = pending.pop()
        term = ungroup(value)
        if not term:
            continue
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        if result := _continuation(term, bindings):
            pending.append(result)
        elif comma := _quantified(term, outer):
            pending.append((term[comma + 1 :], (*bindings, term[1:comma])))
        elif term[0].value in {"¬", "Not"}:
            pending.append((term[1:], bindings))
        elif term[0].value in {"if", "match"}:
            pending.extend(_conditions(term, bindings))
        elif children := list(_logical_parts(term, outer)):
            pending.extend((child, bindings) for child in children)
        elif eq := _direct(term, outer):
            yield eq._replace(binders=bindings)
        elif term[0].value in {"And", "Or", "Iff"}:
            pending.extend((child, bindings) for child in atoms(term[1:]))


def _fields(inner: list[Token]) -> Iterator[list[Token]]:
    outer = group_indices(inner, matching_pairs(inner), 0, len(inner))
    yield from split_at(inner, [i for i in outer if inner[i].value == ","])


def pieces(term: list[Token]) -> Iterator[tuple[list[Token], bool | None]]:
    """Ordinary pairs and lists contain data. Anonymous constructors can mix roles."""
    if len(term) < 2:
        return
    pairs = matching_pairs(term)
    first = term[0].value
    if first in {"[", "⟨"} and pairs.get(0) == len(term) - 1:
        role = False if first == "[" else None
        for item in _fields(term[1:-1]):
            yield item, role
        return
    if first == "#" and term[1].value == "[":
        yield term[1:], False
        return
    cuts = [i for i in group_indices(term, pairs, 0, len(term)) if term[i].value in DATA_OPERATORS]
    if cuts:
        for item in split_at(term, cuts):
            yield item, False

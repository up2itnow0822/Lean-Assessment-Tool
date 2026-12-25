"""Separate the numeric leaves of an operator tree from its action arguments.

Lean.Elab.Extra visits parentheses when collecting the main operands.
For a power, only the base contributes to the common type. A still-open
exponent can delay resolution when only some of the other types are known.
"""

from __future__ import annotations

from collections.abc import Callable

from .application_terms import split_at
from .model import Token
from .type_terms import group_indices, matching_pairs, ungroup

_BINARY = {"+", "-", "*", "/", "%", "&&&", "|||", "^^^"}
_SHIFT = {"<<<", ">>>"}
OPERATORS = _BINARY | _SHIFT | {"^"}


def _delayed(item: list[Token]) -> bool:
    term = ungroup(item)
    return bool(term and term[0].value in {"by", "match"})


def _positions(term: list[Token], outer: list[int], symbols: set[str]) -> list[int]:
    return [i for i in outer if term[i].value in symbols]


def expression_open(term: list[Token], flexible: Callable[[list[Token]], bool]) -> bool:
    """Collect related operands together, including parenthesized subtrees."""
    pending = [term]
    inputs = []
    powers = []
    while pending:
        part = ungroup(pending.pop())
        outer = group_indices(part, matching_pairs(part), 0, len(part))
        binary = _positions(part, outer, _BINARY)
        if binary:
            pending.extend(split_at(part, binary))
            continue
        shifts = _positions(part, outer, _SHIFT)
        if shifts:
            inputs.append(all(_delayed(x) for x in split_at(part, shifts)))
            continue
        power = next((i for i in outer if part[i].value == "^"), None)
        if power is None:
            inputs.append(flexible(part))
        else:
            powers.append(part[power + 1 :])
            pending.append(part[:power])
    if all(inputs):
        return True
    return any(inputs) and any(flexible(t) for t in powers)

"""How a destructuring let inside Id.run constrains the block's result.

A plain let binding can retain its open type until the return statement.
With a pattern the elaborator must first resolve the fields used by
the matcher. A nested tactic or match can postpone this decision.
"""

from __future__ import annotations

from .application_terms import atoms, split_at
from .case_terms import pattern_parts, separate
from .domain_names import free_references
from .identifiers import canonical
from .model import Token
from .number_operators import OPERATORS
from .type_terms import group_indices, matching_pairs, ungroup


def _delayed_fields(pattern: list[Token], subject: list[Token]) -> set[str]:
    _, labels = pattern_parts(pattern)
    term = ungroup(subject)
    items = separate(term)
    if len(items) == 1 and term and term[0].value in {"Prod.mk", "PProd.mk"}:
        items = atoms(term[1:])
    return {
        canonical(field[0].value)
        for field, value in zip(labels, items, strict=False)
        if len(field) == 1 and any(t.value in {"match", "by"} for t in value)
    }


def _participates(term: list[Token], names: set[str]) -> bool:
    return any(name in names for _, name in free_references(term))


def _constrained(result: list[Token], delayed: set[str]) -> bool:
    """A fixed operand can determine a delayed field's type before projection."""
    # Resolving one field cannot close an independent postponed field.
    if not delayed.issubset(name for _, name in free_references(result)):
        return False
    if result[0].value == "if" or result[0].value.startswith("Nat."):
        return True
    if any(t.value == ":" for t in result):
        return True
    cuts = [
        i
        for i in group_indices(result, matching_pairs(result), 0, len(result))
        if result[i].value in OPERATORS - {"^"}
    ]
    # The exponent of a power does not constrain its base.
    return any(not _participates(item, delayed) for item in split_at(result, cuts))


def pattern_result(body: list[Token]) -> bool:
    pairs = matching_pairs(body)
    assign = pairs.get(1, 1) + 1
    if assign >= len(body) or body[assign].value != ":=":
        return False
    outer = group_indices(body, pairs, assign + 1, len(body))
    stop = next((i for i in outer if body[i].value == ";"), None)
    if stop is None or stop + 2 >= len(body) or body[stop + 1].value not in {"return", "pure"}:
        return False
    result = ungroup(body[stop + 2 :])
    if not result or result[0].value in {"by", "match"}:
        return bool(result)
    deferred = _delayed_fields(body[1:assign], body[assign + 1 : stop])
    return bool(deferred) and not _constrained(result, deferred)

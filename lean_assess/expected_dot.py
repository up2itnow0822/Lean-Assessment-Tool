"""Track a written result type through simple function and monadic wrappers."""

from __future__ import annotations

from .identifiers import canonical
from .model import Token
from .names import Declaration
from .result_terms import ResultTerms
from .syntax import FUN_ARROWS
from .type_terms import ARROWS, group_indices, matching_pairs, ungroup


def _payload(body: ResultTerms, typ: list[Token]) -> list[Token]:
    """Require a known outer constructor with exactly its ordinary parameters."""
    scope = body.source.scope_at(body.first)
    name = canonical(typ[0].value)
    nominal = scope.nominal(name).removeprefix("_root_.")
    if nominal not in {"BaseIO", "IO", "Id", "Option", "EIO", "Except"}:
        return []
    if name in body.source.binders or scope._visible(nominal):
        return []
    pairs = matching_pairs(typ)
    groups = group_indices(typ, pairs, 0, len(typ))
    length = 3 if nominal in {"EIO", "Except"} else 2
    return ungroup(typ[groups[-1] :]) if len(groups) == length else []


def _lambda_result(typ: list[Token]) -> list[Token]:
    pairs = matching_pairs(typ)
    for i in group_indices(typ, pairs, 0, len(typ)):
        if typ[i].value in ARROWS:
            return ungroup(typ[i + 1 :])
    return []


def _wrapped(
    body: ResultTerms, term: list[Token], typ: list[Token]
) -> tuple[list[Token], list[Token]]:
    """Follow at most one ordinary lambda and one visible application of pure."""
    if len(term) > 3 and term[0].value in {"fun", "λ"} and term[2].value in FUN_ARROWS:
        if term[1].value == "pure":
            return [], []
        term = ungroup(term[3:])
        typ = _lambda_result(typ)
    if term and typ and term[0].value == "pure":
        n = body.source
        if "pure" in n.binders or n.scope_at(body.first)._find("pure", None):
            return [], []
        term = ungroup(term[1:])
        typ = _payload(body, typ)
    return term, typ


def wrapped_member(body: ResultTerms, typ: list[Token]) -> tuple[int, Declaration] | None:
    """A leading dot refers to the expected type, never to a bare namesake."""
    if len(typ) > 96 or not 2 <= len(body.positions) <= 128:
        return None
    if body.tokens[0].value not in {"(", "fun", "λ", "pure"}:
        return None
    term, value = _wrapped(body, ungroup(body.tokens), ungroup(typ))
    if len(term) < 2 or term[0].value != "." or not value or value[0].kind != "ident":
        return None
    index = body.positions[body.tokens.index(term[1])]
    scope = body.source.scope_at(index)
    return index, scope.binding(value, body.source.binders)

"""Distinguish explicitly shown evidence from explicitly typed executable terms."""

from __future__ import annotations

from .model import CLOSE, Token
from .names import Exports
from .prop_types import PropNames
from .records import Projection
from .type_terms import matching_pairs, ungroup


def _separator(tokens: list[Token], start: int, pairs: dict[int, int]) -> int | None:
    """Lean accepts a show term followed by either fromTerm or byTactic."""
    i = start + 1
    # Bound lookahead and skip balanced groups. An unfinished show must
    # never pick up a delimiter in the next argument or an outer expression.
    while i + 1 < len(tokens) and i - start <= 512:
        word = tokens[i].value
        if word in {"from", "by"}:
            return i if i > start + 1 else None
        if word in CLOSE or word in {"show", ";", ":="}:
            return None
        i = pairs.get(i, i) + 1
    return None


def _standalone(tokens: list[Token], pairs: dict[int, int], first: int, end: int) -> bool:
    """The rest of a tuple or an outer computation need not be a proof."""
    i = first
    while i < end:
        if tokens[i].value in {",", "|>", "▸"}:
            return False
        i = pairs.get(i, i) + 1
    return first < end


def shown_proof(rhs: list[Token], scope: PropNames, binders: Exports) -> bool:
    """Only treat a whole initializer as evidence when its entire result is shown."""
    if not any(t.value == "show" for t in rhs[:32]):
        return False
    terms = ungroup(rhs)
    if not terms or terms[0].value != "show":
        return False
    pairs = matching_pairs(terms)
    separator = _separator(terms, 0, pairs)
    return (
        separator is not None
        and _standalone(terms, pairs, separator + 1, len(terms))
        and scope.proposition(terms[1:separator], binders)
    )


def explicit_results(n: Projection) -> None:
    """Mark data tactics and proof operands while preserving adjacent program terms."""
    t = n.tokens
    covered = n.body
    for i in range(n.body, len(t)):
        if i < covered or t[i].value != "show":
            continue
        if (separator := _separator(t, i, n.pairs)) is None:
            continue
        role = n.scope_at(i).role(t[i + 1 : separator], n.binders)
        first = separator + int(t[separator].value == "from")
        if role is False:
            n.argument(first, len(t), False)
        elif role and i and t[i - 1].value == "(":
            close = n.pairs.get(i - 1)
            if close is not None and _standalone(t, n.pairs, first, close):
                covered = close + 1
                n.hide(i - 1, covered)

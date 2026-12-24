"""Distinguish explicitly shown evidence from explicitly typed executable terms."""

from __future__ import annotations

from .local_types import LocalTypes
from .model import CLOSE, Token
from .names import Exports
from .prop_types import PROOF_VALUES, PropNames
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


def _binder(tokens: list[Token], left: int, split: int) -> bool:
    # Plain names may instead introduce (x y : P). Compound expressions,
    # tactics and holes cannot be a list of binder names.
    first = tokens[left + 1].value
    return first not in PROOF_VALUES | {"by", "sorry", "admit"} and all(
        t.kind == "ident" for t in tokens[left + 1 : split]
    )


def _ascription(tokens: list[Token], pairs: dict[int, int], left: int, end: int) -> list[Token]:
    """Recognize a complete (term : type), without treating a binder as an operand."""
    if not 4 <= end - left <= 512:
        return []
    split = None
    i = left + 1
    while i < end:
        word = tokens[i].value
        if word == ":":
            if split is not None or i == left + 1:
                return []
            split = i
        elif (
            word in {",", ";", ":=", "=>", "↦", "←", "|", "▸"}
            or split is None
            and word in {"if", "unless", "match", "fun", "λ", "let", "have"}
        ):
            return []
        i = pairs.get(i, i) + 1
    if split is None:
        return []
    if _binder(tokens, left, split):
        return []
    return tokens[split + 1 : end]


def _ascribed_proof(rhs: list[Token], scope: PropNames, binders: Exports) -> bool:
    pairs = matching_pairs(rhs)
    i, end = 0, len(rhs) - 1
    while i < end and rhs[i].value == "(" and pairs.get(i) == end:
        if domain := _ascription(rhs, pairs, i, end):
            return scope.proposition(domain, binders)
        i, end = i + 1, end - 1
    return False


def shown_proof(
    rhs: list[Token], scope: PropNames, binders: Exports, types: LocalTypes | None = None
) -> bool:
    """Only treat a whole initializer as evidence when its entire result is shown."""
    if types is None and rhs and rhs[0].value == "(" and _ascribed_proof(rhs, scope, binders):
        return True
    if not any(t.value == "show" for t in rhs[:32]):
        return False
    terms = ungroup(rhs)
    if not terms or terms[0].value != "show":
        return False
    pairs = matching_pairs(terms)
    separator = _separator(terms, 0, pairs)
    if separator is None or not _standalone(terms, pairs, separator + 1, len(terms)):
        return False
    domain = terms[1:separator]
    return scope.proposition(domain, types.context(domain) if types else binders)


def _ascribed_results(n: Projection, types: LocalTypes, native: bool) -> None:
    for left, end in n.pairs.items():
        if left < n.body or n.tokens[left].value != "(":
            continue
        if domain := _ascription(n.tokens, n.pairs, left, end):
            role = types.role(left, domain)
            if role is False:
                n.argument(left + 1, end, False)
            elif role and not native:
                n.hide(left, end + 1)


def explicit_results(n: Projection, types: LocalTypes, native: bool) -> None:
    """Mark data tactics and proof operands while preserving adjacent program terms."""
    _ascribed_results(n, types, native)
    t = n.tokens
    covered = n.body
    for i in range(n.body, len(t)):
        if i < covered or t[i].value != "show":
            continue
        if (separator := _separator(t, i, n.pairs)) is None:
            continue
        role = types.role(i, t[i + 1 : separator])
        first = separator + int(t[separator].value == "from")
        if role is False:
            n.argument(first, len(t), False)
        elif role and not native and i and t[i - 1].value == "(":
            close = n.pairs.get(i - 1)
            if close is not None and _standalone(t, n.pairs, first, close):
                covered = close + 1
                n.hide(i - 1, covered)

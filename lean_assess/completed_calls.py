"""Recognize bounded positional calls immediately before a Lean field selection."""

from __future__ import annotations

from .identifiers import KEYWORDS
from .model import Token
from .records import Projection
from .recursive_layout import term_break
from .type_terms import group_span

BOUNDARIES = {":=", ";", "return", "←", "<-", "then", "else", "do", "=>", "↦", "from", "exact", "("}


def _separate(t: list[Token], i: int) -> bool:
    return t[i].line > t[i - 1].line and t[i].column <= t[i - 1].column and term_break(t, i)


def _head(t: list[Token], reverse: dict[int, int], lower: int, end: int) -> int:
    """Find the head of just the preceding stage. Leave operators to Lean."""
    i = end - 1
    while i > lower and end - i <= 96:
        i = reverse.get(i, i)
        if i <= lower or t[i - 1].value in BOUNDARIES:
            break
        if t[i - 1].value == "." and i >= 2 and t[i - 2].value == "|>":
            return i
        if _separate(t, i):
            break
        i -= 1
    return i if i >= lower and end - i <= 96 else end


def pipe_start(t: list[Token], reverse: dict[int, int], lower: int, end: int) -> int:
    """Keep preceding dot stages when asking for the result of a pipeline."""
    first = _head(t, reverse, lower, end)
    while lower + 2 <= first < end and t[first - 1].value == "." and t[first - 2].value == "|>":
        if end - first >= 96:
            return end
        first = _head(t, reverse, lower, first - 2)
    return first if end - first <= 96 else end


def _projection(n: Projection, i: int, end: int) -> int:
    """A field following a grouped operand is part of that operand."""
    close = n.pairs.get(i)
    if close is not None and close + 2 < end and n.tokens[close + 1].value == ".":
        return close + 2
    return i


def _atom(token: Token) -> bool:
    # Proof projection removes argument names from the program graph. A
    # parenthesized and an unparenthesized witness still occupy one slot.
    return token.kind == "ident" and (token.value not in KEYWORDS or token.value == "sorry")


def _after_argument(n: Projection, i: int, end: int) -> int:
    if i in n.pairs:
        close = n.pairs[i]
        if close >= end or (close > i + 2 and n.tokens[i + 2].value == ":="):
            return end + 1
        field = _projection(n, i, end)
        return field + 1 if field != i else close + 1
    if _atom(n.tokens[i]) or n.tokens[i].kind in {"number", "literal"}:
        return i + 1
    if n.tokens[i].value == "." and i + 1 < end and _atom(n.tokens[i + 1]):
        return i + 2
    return end + 1


def _arity(n: Projection, names: dict[int, str], first: int, end: int) -> int | None:
    """Count explicit arguments. Skip full groups and decline named or implicit calls."""
    if first >= end or first not in names:
        return None
    i, count = first + 1, 0
    while i < end and count < 12:
        i = _after_argument(n, i, end)
        if i > end:
            return None
        count += 1
    return count if i == end else None


def _stage(n: Projection, reverse: dict[int, int], end: int) -> tuple[int, int] | None:
    """A lambda's last token cannot supply the result of the entire group."""
    t = n.tokens
    if t[end].value == ")" and end in reverse:
        lower = reverse[end] + 1
    elif t[end].value == "|>":
        lower = _head(t, reverse, n.body, end)
    else:
        return None
    lower, end = group_span(t, n.pairs, lower, end)
    first = _head(t, reverse, lower, end)
    if first != lower and not (first >= 2 and t[first - 2].value == "|>"):
        return None
    return _projection(n, first, end), end


def completed_calls(n: Projection, names: dict[int, str]) -> dict[int, tuple[int, int]]:
    """Map each method token to the head and supplied arity of a grouped or piped input."""
    t = n.tokens
    reverse = {end: start for start, end in n.pairs.items()}
    result = {}
    for i in names:
        end = i - 2
        if end < n.body or t[i - 1].value != ".":
            continue
        stage = _stage(n, reverse, end)
        if stage is None:
            continue
        first, end = stage
        if (count := _arity(n, names, first, end)) is not None:
            result[i] = first, count
    return result

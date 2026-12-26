"""Read a single Lean argument, including fixed-width literal suffixes."""

from __future__ import annotations

from .model import Token
from .records import Projection
from .sequence_literals import opener


def _prefix(op: Token, arg: Token) -> bool:
    if op.end != arg.start:
        return False
    if op.value in {".", "?", "@"}:
        return arg.kind == "ident"
    return op.value == "-" and arg.kind == "number"


def _primary(n: Projection, start: int, end: int) -> int:
    """Consume a group, array literal, identifier, goal or primitive literal."""
    if start >= end:
        return start
    token = n.tokens[start]
    if start in n.pairs:
        close = n.pairs[start]
        return close + 1 if close < end else start
    if start + 1 < end:
        arg = n.tokens[start + 1]
        if opener(n.tokens, start) > start or (token.value == "#" and arg.value == "{"):
            close = n.pairs.get(start + 1, end)
            return close + 1 if close < end else start
        if _prefix(token, arg):
            return start + 2
    return start + int(token.kind in {"ident", "literal", "number"})


def vector_suffix(t: list[Token], i: int, end: int) -> bool:
    """Init/Data/BitVec/Basic requires both sides of the operator to touch."""
    if i <= 0 or i + 1 >= end or t[i].value not in {"#", "#'"}:
        return False
    if t[i - 1].end != t[i].start or t[i].end != t[i + 1].start:
        return False
    return t[i].value == "#'" or t[i - 1].kind == "number"


def _postfix(n: Projection, stop: int, end: int) -> int:
    t = n.tokens
    word = t[stop].value
    if word == "." and stop + 1 < end and t[stop + 1].kind in {"ident", "number"}:
        return stop + 2
    if word == "[" and n.pairs.get(stop, end) < end:
        after = n.pairs[stop] + 1
        if after < end and t[after].value in {"?", "!"}:
            return after + 1
        return after
    if vector_suffix(t, stop, end) or (word == "'" and t[stop - 1].value == "]"):
        after = _primary(n, stop + 1, end)
        if after > stop + 1:
            return after
    return stop


def atom_end(n: Projection, start: int, end: int) -> int:
    """Stop before another argument. Bound overlapping scans of long chains."""
    stop = _primary(n, start, end)
    for _ in range(128):
        if stop <= start or stop >= end or n.tokens[stop].start != n.tokens[stop - 1].end:
            return stop
        after = _postfix(n, stop, end)
        if after == stop:
            return stop
        stop = after
    return start

"""Find the value before a dot in expressions such as shelves.1[0]?.map f."""

from __future__ import annotations

from collections.abc import Iterator

from .identifiers import canonical
from .model import Token
from .names import Declaration
from .receiver_values import grouped_owner
from .records import Projection
from .sequence_literals import prefix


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
        if tokens[i].kind == "number" and i > first and tokens[i - 1].value == ".":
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
        if start is not None and start >= first and (owner := grouped_owner(n, start, dot)):
            yield start, dot + 1, canonical(tokens[dot + 1].value), owner

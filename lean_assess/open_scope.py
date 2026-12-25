"""Resolve a term-local namespace before classifying a complete result."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Self

from .model import Token
from .notation import Judgments
from .resolution import Resolution
from .type_terms import group_span, matching_pairs


def open_separator(
    tokens: list[Token], pairs: dict[int, int], start: int, stop: int
) -> tuple[int | None, int]:
    """Return the end of the header and the amount scanned, even on malformed input."""
    i = start + 1
    while i < stop:
        token = tokens[i]
        if token.value == "in":
            return (i if i > start + 1 else None), i - start
        if token.kind != "ident" and token.value not in {"(", ",", "→", "->"}:
            break
        i = pairs.get(i, i) + 1
    return None, i - start


def _open_prefix(
    tokens: list[Token], pairs: dict[int, int], first: int, end: int
) -> tuple[int, int, int] | None:
    start, stop = group_span(tokens, pairs, first, end)
    if start >= stop or tokens[start].value != "open":
        return None
    split, _ = open_separator(tokens, pairs, start, min(stop, 512))
    if split is None or split + 1 >= stop:
        return None
    return start, split, stop


@dataclass
class OpenScope(Resolution):
    """An expression can make names and syntax visible together."""

    notation: Judgments = field(default_factory=Judgments)

    def inside_open(self, header: list[Token]) -> Self:
        opened = self.opened.inside(header, self.open_targets)
        return replace(self, opened=opened, notation=self.notation.inside(opened))

    def opened_value(self, tokens: list[Token]) -> tuple[Self, list[Token]]:
        """Strip whole open prefixes, including nested and parenthesized opens."""
        if not tokens or tokens[0].value not in {"open", "("}:
            return self, tokens
        if not any(t.value == "open" for t in tokens[:32]):
            return self, tokens
        pairs = matching_pairs(tokens)
        first, end = 0, len(tokens)
        scope = self
        while first < 512 and (op := _open_prefix(tokens, pairs, first, end)):
            start, split, end = op
            scope = scope.inside_open(tokens[start + 1 : split])
            first = split + 1
        if not first:
            return self, tokens
        result = tokens[first:end]
        if scope.notation is not self.notation:
            scope.notation.mark_punctuation(result)
        return scope, result

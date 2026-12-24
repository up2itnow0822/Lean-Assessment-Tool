"""A shared view of a program's result after excluding proof expressions."""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property

from .model import Span, Token, contains
from .records import Projection
from .syntax import outer_indices


@dataclass
class ResultTerms:
    """Keep positions in the original token stream for scopes and locations."""

    source: Projection
    spans: list[Span]

    @cached_property
    def positions(self) -> list[int]:
        n = self.source
        indices = range(n.body, len(n.tokens))
        if not self.spans:
            return list(indices)
        return [i for i in indices if not contains(self.spans, n.tokens[i].start)]

    @property
    def first(self) -> int:
        return self.positions[0] if self.positions else len(self.source.tokens)

    @cached_property
    def tokens(self) -> list[Token]:
        return [self.source.tokens[i] for i in self.positions]

    @cached_property
    def arms(self) -> dict[int, int]:
        """Map each direct branch marker to its first remaining program token."""
        if not self.positions:
            return {}
        head = self.source.tokens[self.first].value
        if head not in {"if", "bif", "match", "|"}:
            return {}
        markers = {"then", "else"} if head in {"if", "bif"} else {"=>"}
        result = {}
        for i in outer_indices(self.tokens, 1):
            word = self.tokens[i].value
            # A nested program needs a separate expected type. An excluded
            # local proof cannot change this or a sibling's expected type.
            if word in {"if", "bif", "match", "let", "have", "fun", "λ", "do", "where"}:
                return {}
            if word in markers and i + 1 < len(self.positions):
                result[self.positions[i]] = self.positions[i + 1]
        return result

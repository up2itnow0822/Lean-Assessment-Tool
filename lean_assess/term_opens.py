"""Track names opened for one expression, including nested and renamed opens."""

from __future__ import annotations

from .local_scopes import LocalScopes
from .open_scope import open_separator
from .records import Projection
from .recursive_layout import Scope
from .type_terms import group_span


def opened_span(n: Projection, first: int, end: int) -> tuple[int, int]:
    """Find the value of a complete `open … in`, preserving its ascription.

    Discard a pair of parentheses only when it wraps an entire open.
    In particular `(open A in proof) ▸ amount` still returns an amount.
    """
    while first < end:
        start, stop = group_span(n.tokens, n.pairs, first, end)
        if start not in n.open_labels or start >= stop:
            break
        while start < stop and start in n.open_labels:
            start += 1
        first, end = start, stop
    return first, end


class TermOpens(LocalScopes):
    def _split(self, start: int) -> int | None:
        stop = min(len(self.t), start + 1 + self.remaining)
        split, scanned = open_separator(self.t, self.n.pairs, start, stop)
        self.remaining -= scanned
        return split

    def _open(self, start: int, split: int) -> None:
        first = split + 1
        # A comma, close delimiter, next branch or statement can end this term.
        # Keep the lexical depth of the surrounding line for a wrapped body.
        indent = self._indent(start) + int(self.t[start].column > self._indent(start))
        limit = self.n.initializer_limits.get(start, len(self.t))
        parent = self.n.scope_at(start)
        scope = parent.inside_open(self.t[start + 1 : split])
        notation = scope.notation if scope.notation is not parent.notation else None
        stop = self._scope_end(first, first - 1, limit, Scope(indent), notation)
        self.remaining -= stop - start
        if self.remaining < 0 or stop <= first:
            return
        if notation:
            local = self.t[first:stop]
            notation.mark_punctuation(local)
            self.t[first:stop] = local
        self.n.open_labels.update(range(start, first))
        self.n.open_terms.add(first)
        for i in range(first, stop):
            self.n.expression_scopes[i] = scope

    def index(self) -> None:
        for i, t in enumerate(self.t):
            if t.value == "open" and (split := self._split(i)) is not None:
                self._open(i, split)

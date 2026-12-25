"""Track names opened for one expression, including nested and renamed opens."""

from __future__ import annotations

from dataclasses import replace

from .local_scopes import LocalScopes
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
        i = start + 1
        while i < len(self.t) and self.remaining > 0:
            self.remaining -= 1
            if self._word(i) == "in":
                return i
            if self.t[i].kind != "ident" and self._word(i) not in {"(", ",", "→", "->"}:
                return None
            i = self.n.pairs.get(i, i) + 1
        return None

    def _open(self, start: int, split: int) -> None:
        first = split + 1
        # A comma, close delimiter, next branch or statement can end this term.
        # Keep the lexical depth of the surrounding line for a wrapped body.
        indent = self._indent(start) + int(self.t[start].column > self._indent(start))
        limit = self.n.initializer_limits.get(start, len(self.t))
        stop = self._scope_end(first, first - 1, limit, Scope(indent))
        self.remaining -= stop - start
        if self.remaining < 0 or stop <= first:
            return
        parent = self.n.scope_at(start)
        opened = parent.opened.inside(self.t[start + 1 : split], parent.open_targets)
        notation = parent.notation.inside(opened)
        if notation is not parent.notation:
            local = self.t[first:stop]
            notation.mark_colons(local)
            self.t[first:stop] = local
        scope = replace(parent, opened=opened, notation=notation)
        self.n.open_labels.update(range(start, first))
        self.n.open_terms.add(first)
        for i in range(first, stop):
            self.n.expression_scopes[i] = scope

    def index(self) -> None:
        for i, t in enumerate(self.t):
            if t.value == "open" and (split := self._split(i)) is not None:
                self._open(i, split)

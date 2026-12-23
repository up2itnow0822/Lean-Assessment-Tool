"""Shared, bounded syntax for local terms and lexical binders."""

from __future__ import annotations

from bisect import bisect_left

from .records import Projection
from .recursive_layout import Body, Scope
from .syntax import BINDER_PREFIXES, LOCAL_BINDINGS


class LocalScopes:
    def __init__(self, projection: Projection):
        self.n = projection
        self.t = projection.tokens
        # Nested, incomplete input can cause repeated visits to the same tail.
        self.remaining = 8 * len(self.t) + 96

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _indent(self, i: int) -> int:
        line = self.t[i].line
        first = bisect_left(self.t, line, hi=i, key=lambda t: t.line)
        return self.t[first].column

    def _body_start(self, separator: int) -> int:
        first = separator + int(self._word(separator) == ":=")
        if self._word(first) == "by" and first + 1 < len(self.t):
            first += 1
        return min(first, len(self.t) - 1)

    def body_end(self, base: int, separator: int) -> int | None:
        """Only a comma following the equation body can precede another helper."""
        # An inline "let rec" can be farther right than the entire next
        # line. Respect the first term or pattern before testing indentation.
        first = self._body_start(separator)
        column = min(self.t[base].column, self.t[first].column)
        body = Body(self.t[first], column)
        i = separator
        while i < len(self.t):
            self.remaining -= 1
            if self.remaining < 0:
                return None
            if body.ended(self.t[i], self.t[i - 1], self._word(i + 1)):
                break
            i = self.n.pairs.get(i, i) + 1
        return i

    def _binding_at(self, first: int, i: int) -> int | None:
        """A parameter or pattern can introduce a new local with this spelling."""
        for j in range(i - 1, max(first, i - 96) - 1, -1):
            v = self.t[j].value
            if v == "in" and self._word(i + 1) == "in":
                # The second loop variable in "for a in xs, b in ys".
                continue
            if v in {":=", "=>", ";", "return", "exact", "in", "with"}:
                break
            if v in BINDER_PREFIXES or v in {"|", "intro", "for"}:
                return j
        return None

    def _shadow_end(self, binder: int, i: int, end: int) -> int:
        """A lambda owns indented lines and nested let continuations."""
        kind = self.t[binder].value
        local = kind in LOCAL_BINDINGS and i == binder + 1
        indent = self._indent(binder)
        own_line = kind == "intro" and self.t[binder].column == indent
        scope = Scope(
            indent + int(not local and not own_line),
            pending=int(local),
            block=kind == "intro",
            pattern=kind in {"|", "for"},
        )
        j = binder + 1
        while j < end:
            self.remaining -= 1
            if self.remaining < 0:
                return end
            if j > i and scope.ended(self.t[j], self._word(j - 1)):
                break
            j = self.n.pairs.get(j, j) + 1
        return j

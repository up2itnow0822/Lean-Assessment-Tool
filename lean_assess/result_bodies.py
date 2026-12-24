"""Follow a known data result without assigning that role to tests or arguments."""

from __future__ import annotations

from collections.abc import Callable, Iterator

from .model import Span
from .pair_fields import Pair, project_pair
from .records import Projection
from .recursive_layout import Scope
from .syntax import LOCAL_BINDINGS
from .type_terms import lambda_arrow


class ResultBodies:
    def __init__(self, n: Projection, resume: Callable[[int], int | None]):
        self.n = n
        self.t = n.tokens
        self.pairs = n.pairs
        self.resume = resume
        self.remaining = 8 * len(self.t) + 96

    def _outer(self, first: int, end: int) -> Iterator[int]:
        while first < end and self.remaining > 0:
            self.remaining -= 1
            yield first
            first = self.pairs.get(first, first) + 1

    def _branches(self, first: int, end: int) -> Iterator[Span]:
        depth, start = 0, None
        for i in self._outer(first, end):
            word = self.t[i].value
            if word in {"if", "bif"}:
                depth += 1
            elif word == "then" and depth == 1:
                start = i + 1
            elif word == "else":
                depth -= 1
                if not depth and start is not None:
                    yield start, i
                    yield i + 1, end
                    return

    def _inside(self, first: int, end: int, product: bool) -> Iterator[Span]:
        """Only an expected product makes the comma-separated terms data."""
        if product:
            for i in self._outer(first, end):
                if self.t[i].value == ",":
                    yield first, i
                    first = i + 1
        yield first, end

    def _arms(self, first: int, end: int) -> Iterator[Span]:
        """Ignore patterns and keep nested matches inside their own arm."""
        start = None
        pattern = self.t[first].value == "|"
        scope = Scope(0, block=True)
        for i in self._outer(first + 1, end):
            t = self.t[i]
            if start is not None:
                if not scope.ended(t, self.t[i - 1].value) or t.value != "|":
                    continue
                yield start, i
                start = None
            if t.value == "|":
                pattern = True
            elif pattern and t.value == "=>":
                start = i + 1
                pattern = False
                scope = Scope(0, block=True)
        if start is not None:
            yield start, end

    def _after(self, start: int, end: int) -> int:
        stop = self.resume(start)
        if stop is None or stop <= start or stop >= end:
            return end
        return stop + int(self.t[stop].value == ";")

    def _parts(self, first: int, end: int, product: bool) -> Iterator[Span]:
        word = self.t[first].value
        if word in {"fun", "λ"}:
            offset = lambda_arrow(self.t[first + 1 : min(first + 97, end)])
            if offset:
                yield first + offset + 2, end
        elif word == "(" and self.pairs.get(first) == end - 1:
            yield from self._inside(first + 1, end - 1, product)
        elif word in {"if", "bif"}:
            yield from self._branches(first, end)
        elif word in {"match", "|"}:
            yield from self._arms(first, end)
        elif word in LOCAL_BINDINGS:
            yield self._after(first, end), end
        elif word == "by" and first + 1 < end and self.t[first + 1].value == "exact":
            yield first + 2, end

    def _values(self, first: int, end: int, product: bool) -> Iterator[Span]:
        """Bound repeated work on deeply nested or incomplete expressions."""
        pending = [(first, end)]
        while pending and self.remaining > 0:
            start, stop = pending.pop()
            self.remaining -= 1
            if start >= stop:
                continue
            yield start, stop
            pending.extend(self._parts(start, stop, product))

    def _step(self, first: int, end: int, layout: Pair) -> None:
        """Only follow the first assigned goal. A constructor splits the pair."""
        while first < end and self.t[first].value in {"let", "have"}:
            first = self._after(first, end)
        if first < end and self.t[first].value == "constructor":
            if not layout.first:
                return
            layout = layout.first
            first += 1
            while first < end and self.t[first].value in {";", "·"}:
                first += 1
        self._assigned_pair(first, end, layout)

    def _assigned_pair(self, first: int, end: int, layout: Pair) -> None:
        """The entire assigned term must be a tuple, without a projection or operator."""
        if first + 1 >= end or self.t[first].value not in {"exact", "refine", "refine'"}:
            return
        stop = self.pairs.get(first + 1, first) + 1
        if (
            stop < end
            and self.t[stop].line == self.t[first].line
            and self.t[stop].value not in {";", "<;>"}
        ):
            return
        if stop <= end:
            project_pair(self.n, first + 1, stop, layout)

    def project(self, first: int, end: int, product: bool, layout: Pair | None) -> None:
        # Follow the pair only along the direct result path. Its shape
        # cannot describe arbitrary branches inside a call's arguments.
        if layout:
            for i, j in self._values(first, end, False):
                if self.t[i].value == "by":
                    self._step(i + 1, j, layout)
                elif self.t[i].value in {"(", "⟨"} and self.pairs.get(i + 1) != j - 2:
                    # A single inner group will be visited on its own.
                    # Repeatedly peeling the entire stack here is quadratic.
                    project_pair(self.n, i, j, layout)
        for i, j in self._values(first, end, product):
            if self.t[i].value == "by":
                self.n.argument(i, j, False)

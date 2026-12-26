"""Follow a known data result without assigning that role to tests or arguments."""

from __future__ import annotations

from collections.abc import Callable, Iterator

from .model import Span
from .pair_fields import Pair, ascribed_pairs, project_pair
from .pair_steps import PairSteps
from .records import Projection
from .recursion import RecursiveGroups
from .recursive_layout import RESULT_TAIL, Scope
from .result_helpers import ResultHelpers
from .statements import statements
from .syntax import LOCAL_BINDINGS
from .type_terms import lambda_arrow


class ResultBodies:
    def __init__(
        self, n: Projection, resume: Callable[[int], int | None], bindings: RecursiveGroups
    ):
        self.n = n
        self.t = n.tokens
        self.remaining = 8 * len(self.t) + 96
        self.pairs = n.pairs
        self.resume = resume
        self.helpers = ResultHelpers(n, bindings)

    def _outer(self, first: int, end: int) -> Iterator[int]:
        while first < end and self.remaining > 0:
            self.remaining -= 1
            yield first
            first = self.pairs.get(first, first) + 1

    def expression_end(self, first: int, end: int) -> int:
        return next((i for i in self._outer(first, end) if self.t[i].value in RESULT_TAIL), end)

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

    def arms(self, first: int, end: int) -> Iterator[tuple[int, int, int]]:
        """Return each body with the number of patterns before its arrow."""
        start = None
        count = int(self.t[first].value == "|")
        scope = Scope(0, block=True)
        for i in self._outer(first + 1, end):
            t = self.t[i]
            if start is not None:
                if not scope.ended(t, self.t[i - 1].value) or t.value != "|":
                    continue
                yield start, i, count
                start = None
            if t.value == "|":
                count = 1
            elif count and t.value == ",":
                count += 1
            elif count and t.value == "=>":
                start = i + 1
                scope = Scope(0, block=True)
        if start is not None:
            yield start, end, count

    def _after(self, start: int, end: int) -> int:
        stop = self.resume(start)
        if stop is None or stop <= start or stop >= end:
            return end
        self.helpers.record(start, stop, end)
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
            for a, b, _ in self.arms(first, end):
                yield a, b
        elif word in LOCAL_BINDINGS:
            yield self._after(first, end), end
        else:
            yield from self._terms(first, end)

    def _terms(self, first: int, end: int) -> Iterator[Span]:
        word = self.t[first].value
        if word == "by" and first + 1 < end and self.t[first + 1].value == "exact":
            yield first + 2, end
        elif word == "show":
            for i in self._outer(first + 1, end):
                if self.t[i].value == "from":
                    yield i + 1, end
                    return
        else:
            yield from self.helpers.returned(first, end)

    def _values(
        self, first: int, end: int, product: bool, *, stop_at_lambda: bool = False
    ) -> Iterator[tuple[int, int, int]]:
        """Track the extra hypotheses taken by dependent conditionals."""
        pending = [(first, end, 0)]
        while pending and self.remaining > 0:
            start, stop, extra = pending.pop()
            self.remaining -= 1
            if start >= stop:
                continue
            yield start, stop, extra
            if stop_at_lambda and self.t[start].value in {"fun", "λ", "|"}:
                continue
            for a, b in self._parts(start, stop, product):
                pending.append((a, b, extra + int((a, b) in self.helpers.evidence)))

    def _last_action(self, first: int, end: int) -> Span | None:
        """In a do sequence only its final action determines the type of the result."""
        self.remaining -= end - first
        if self.remaining <= 0:
            return None
        outer = None
        last = None
        for i, block, start in statements(self.t, self.pairs, first, end):
            if outer is None:
                outer = block
            if start and block is outer:
                last = i
        return (last, end) if last else None

    def direct(self, first: int, end: int, *, stop_at_lambda: bool = False) -> Iterator[Span]:
        """Only direct results inherit a constructor layout, never call operands."""
        pending = [(first, end)]
        while pending:
            for i, j, _ in self._values(*pending.pop(), False, stop_at_lambda=stop_at_lambda):
                word = self.t[i].value
                if word == "by" and i + 2 < j and self.t[i + 1].value in {"refine", "refine'"}:
                    yield i + 2, j
                elif word == "return" and i + 1 < j:
                    yield i + 1, j
                else:
                    yield i, j
                if word == "do" and (last := self._last_action(i, j)):
                    pending.append(last)
                if word == "let" and (loop := self.helpers.returned_loop(i, j)):
                    pending.append((loop[0], self.expression_end(*loop)))

    def lambdas(self, first: int, end: int) -> Iterator[tuple[int, int, int]]:
        """Yield alternative functions before consuming their input arguments."""
        for i, j, extra in self._values(first, end, False, stop_at_lambda=True):
            if self.t[i].value in {"fun", "λ"} and extra <= 96:
                yield i, j, extra

    def annotations(self) -> None:
        """An explicit result type applies locally, even inside a different expression."""
        for first, end, layout in ascribed_pairs(self.n):
            if self.remaining <= 0:
                break
            self.project(first, end, not layout.property, layout)

    def locals(self, bodies: dict[int, tuple[int, Pair]]) -> None:
        """The declared result of each recursive helper belongs only to that helper."""
        for first, (end, layout) in bodies.items():
            if self.remaining <= 0:
                break
            self.project(first, end, not layout.property, layout)

    def project(self, first: int, end: int, product: bool, layout: Pair | None) -> None:
        # Follow the pair only along the direct result path. Its shape
        # cannot describe arbitrary branches inside a call's arguments.
        if layout:
            # A trailing where finally with no local definitions still
            # ends the last value. Its steps can fill holes from both arms.
            end = self.expression_end(first, end)
            steps = PairSteps(self.n)
            for i, j, _ in self._values(first, end, False):
                if self.t[i].value == "by":
                    steps.project(i + 1, j, layout)
                elif self.t[i].value in {"(", "⟨"} and self.pairs.get(i + 1) != j - 2:
                    # A single inner group will be visited on its own.
                    # Repeatedly peeling the entire stack here is quadratic.
                    project_pair(self.n, i, j, layout)
        for i, j, _ in self._values(first, end, product):
            if self.t[i].value == "by":
                self.n.argument(i, j, False)

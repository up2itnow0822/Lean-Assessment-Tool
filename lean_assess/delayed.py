"""Associate explicitly deferred fields and arguments with their supplying tactics."""

from __future__ import annotations

from bisect import bisect_left
from collections import Counter, deque
from collections.abc import Iterator
from dataclasses import dataclass, field

from .identifiers import canonical
from .model import Span, Token, contains
from .records import Projection
from .recursive_layout import Scope
from .syntax import QUANTIFIERS

REFINES = {"refine", "refine'"}
FOCUS = {"case", "case'", "·", "next"}
SOLVE = {"exact", "rfl", "trivial", "sorry", "admit", "assumption", "decide", "native_decide"}
SEPARATORS = {";", "<;>"}
END = {"where", "finally", "termination_by", "decreasing_by"}
Hole = tuple[str, bool | None]


def _order(t: list[Token], permutations: list[list[tuple[int, int]]]) -> dict[int, int]:
    """Compose nested named-argument permutations, innermost first."""
    order: dict[int, int] = {}
    remaining = 4 * len(t) + 96

    def size(fields: list[tuple[int, int]]) -> int:
        return sum(b - a for a, b in fields)

    for fields in sorted(permutations, key=size):
        remaining -= size(fields)
        if remaining < 0:
            break
        indices = []
        for a, b in fields:
            group = [i for i in range(a, b) if t[i].value in {"?", "_"}]
            indices.extend(sorted(group, key=lambda i: order.get(i, i)))
        order.update(zip(indices, sorted(indices), strict=True))
    return order


class Goals:
    """Named cases can arrive in any order. A bullet claims the next remaining goal."""

    def __init__(self, holes: list[Hole]):
        names = Counter(name for name, _ in holes)
        self.named = {
            name: i for i, (name, _) in enumerate(holes) if name != "_" and names[name] == 1
        }
        self.pending = {i: proof for i, (_, proof) in enumerate(holes)}
        self.queue = deque(self.pending)
        self.ordered = True

    def rotate(self, word: str, amount: str) -> None:
        # Bound repeated rotations and do not parse arbitrary-size numeric text.
        if len(self.queue) > 128 or len(amount) > 5 or not amount.isdecimal():
            self.ordered = False
            return
        self.queue = deque(i for i in self.queue if i in self.pending)
        self.queue.rotate(int(amount) * (-1 if word == "rotate_left" else 1))

    def select(self, word: str, label: str) -> bool | None:
        if word in {"case", "case'"}:
            i = self.named.get(canonical(label))
            if i is not None and i in self.pending:
                return self.pending.pop(i)
        elif self.ordered and (word in {"·", "next", "{"} or word in SOLVE):
            while self.queue and self.queue[0] not in self.pending:
                self.queue.popleft()
            if self.queue:
                return self.pending.pop(self.queue.popleft())
        # Other tactics can introduce, reorder or solve multiple goals.
        self.ordered = False
        return None


@dataclass(slots=True)
class Boundary:
    """Keep a nested conditional inside a step and the next outer arm outside."""

    split: bool
    scope: Scope = field(default_factory=lambda: Scope(0, block=True))
    quantified: bool = False

    def ends(self, token: Token, previous: str) -> bool:
        word = token.value
        if word in QUANTIFIERS:
            self.quantified = True
        elif word == "," and self.quantified:
            self.quantified = False
            return False
        return (
            word in END or (self.split and word in SEPARATORS) or self.scope.ended(token, previous)
        )


class Steps:
    """Share the same tactic boundaries for constructors and their deferred arguments."""

    def __init__(self, projection: Projection):
        self.n = projection
        self.t = projection.tokens
        self.remaining = 8 * len(self.t) + 96

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _indent(self, start: int, sequence: bool) -> int:
        first = self.t[start]
        # An inline "where finally all_goals" can continue on the next
        # line relative to the declaration, well left of "all_goals".
        if sequence and self._word(start - 1) == "finally" and self.t[start - 1].line == first.line:
            line = bisect_left(self.t, first.line, hi=start, key=lambda t: t.line)
            return self.t[line].column + 1
        return first.column + int(not sequence)

    def _through(self, start: int, stop: int, *, sequence: bool = False) -> int:
        """Respect the enclosing group and the indentation of adjacent branches."""
        first = self.t[start]
        boundary = Boundary(not sequence and first.value not in FOCUS)
        indent = self._indent(start, sequence)
        i = start
        while i < stop:
            self.remaining -= 1
            if self.remaining < 0:
                return start
            t = self.t[i]
            if boundary.ends(t, self._word(i - 1)):
                break
            if t.line > first.line and t.column < indent:
                break
            i = self.n.pairs.get(i, i) + 1
        return min(i, stop)

    def _steps(self, i: int, stop: int) -> Iterator[tuple[int, int]]:
        while i < stop:
            end = self._through(i, stop)
            if end <= i:
                return
            yield i, end
            i = end + int(self._word(end) in SEPARATORS)

    def _label(self, i: int, end: int, wildcards: bool) -> str:
        t = self.t[i]
        if t.value == "?" and i + 1 < end:
            label = self.t[i + 1]
            if label.kind == "ident" and label.start == t.end:
                return canonical(label.value)
        if wildcards and t.value == "_" and self._word(i - 1) != "?":
            return "_"
        return ""

    def _placeholders(self, start: int, end: int, wildcards: bool) -> Iterator[tuple[int, str]]:
        self.remaining -= end - start
        if self.remaining < 0:
            return
        i = start
        while i < end:
            if self._word(i) == "by" and i + 1 < end:
                # A nested tactic block owns all of its holes, even if
                # the entire block already lies inside a proof argument.
                i = self._through(i + 1, end, sequence=True)
                continue
            if label := self._label(i, end, wildcards):
                yield i, label
            i += 1


class Delayed(Steps):
    """Use already classified proof spans to select only their delayed steps."""

    def __init__(
        self,
        projection: Projection,
        initial: list[Span],
        data: set[int],
        permutations: list[list[tuple[int, int]]],
        previous: dict[int, int],
    ):
        super().__init__(projection)
        self.initial = initial
        self.data = data
        self.order = _order(self.t, permutations)
        self.previous = previous
        self.refined: set[int] = set()

    def _role(self, i: int) -> bool | None:
        if contains(self.initial, self.t[i].start):
            return True
        return False if i in self.data else None

    def _holes(
        self, start: int, end: int, wildcards: bool = False, *, refine: bool = False
    ) -> list[Hole]:
        holes = {
            i: (label, self._role(i))
            for i, label in self._placeholders(start, end, wildcards)
            if i not in self.refined
        }
        if refine:
            # refine owns its placeholders. They are no longer available
            # for the declaration's later where-finally sequence.
            self.refined.update(holes)
        if self.order:
            return [holes[i] for i in sorted(holes, key=lambda i: self.order.get(i, i))]
        return list(holes.values())

    def _value(self, start: int, end: int) -> None:
        """An exact term can itself be a tactic producing data."""
        if self._word(start) in {"case", "case'", "next"}:
            start = next((i + 1 for i in range(start, end) if self._word(i) == "=>"), end)
        elif self._word(start) == "{":
            start, end = start + 1, end - 1
        elif self._word(start) in {"·", "all_goals"}:
            start += 1
        for i, j in self._steps(start, end):
            if self._word(i) in {"let", "have", "skip"}:
                continue
            if self._word(i) in REFINES or self._word(i) == "exact":
                self.n.argument(i + 1, j, False)
            break

    def _targets(self, goals: Goals, first: int, end: int) -> bool | None:
        """A shared case can assign multiple goals, in any order."""
        word = self._word(first)
        roles = [goals.select(word, self._word(first + 1))]
        if word in {"case", "case'"}:
            for i in range(first + 2, end):
                if self._word(i) == "=>":
                    break
                if self._word(i) == "|":
                    roles.append(goals.select(word, self._word(i + 1)))
        if False in roles:
            return False
        return True if all(roles) else None

    def _focus(self, i: int, j: int) -> tuple[int, int]:
        """Parenthesized case steps can share one line without sharing a goal."""
        first, end = i, j
        while self._word(first) == "(" and self.n.pairs.get(first) == end - 1:
            first, end = first + 1, end - 1
        if self._word(first) in FOCUS:
            return first, end
        return i, j

    def _select(self, holes: list[Hole], begin: int, end: int) -> None:
        goals = Goals(holes)
        for i, j in self._steps(begin, end):
            word = self._word(i)
            if word in {"rotate_left", "rotate_right"}:
                goals.rotate(word, self._word(i + 1) if j > i + 1 else "1")
                continue
            first, stop = self._focus(i, j)
            proof = self._targets(goals, first, stop)
            if proof:
                self.n.hide(i, j)
            elif proof is False:
                self._value(first, stop)
            if not goals.pending:
                break

    def _shared(self, holes: list[Hole], first: int, begin: int, end: int) -> bool:
        """A shared step that also fills a data position is executable."""
        if self._word(first) != "<;>" and self._word(begin) != "all_goals":
            return False
        if self._word(first) == "<;>" and all(role for _, role in holes):
            # This combinator targets the new subgoals only. The next
            # outer step may still supply an independent value.
            self.n.hide(first, self._through(begin, end))
        elif any(role is False for _, role in holes):
            self._value(begin, end)
        return True

    def _supply(self, holes: list[Hole], first: int, begin: int, *, isolated: bool) -> None:
        if not any(role is not None for _, role in holes) or begin >= len(self.t):
            return
        end = self._through(begin, len(self.t), sequence=True)
        if begin >= end:
            return
        if isolated and all(proof for _, proof in holes):
            self.n.hide(first, end)
            return
        if self._shared(holes, first, begin, end):
            return
        if self._word(begin) == "{" and self.n.pairs.get(begin) == end - 1:
            begin, end = begin + 1, end - 1
        self._select(holes, begin, end)

    def _isolated(self, start: int) -> bool:
        """Assigned locals, unlike earlier tactics, leave the original goal in place."""
        while start in self.previous and self.remaining > 0:
            self.remaining -= 1
            start = self.previous[start]
        return self._word(start - 1) in {"by", "·", "=>", "{"}

    def _refine(self, start: int) -> None:
        stop = self._through(start, len(self.t))
        if stop <= start + 1:
            return
        holes = self._holes(start + 1, stop, self._word(start) == "refine'", refine=True)
        follow = stop + int(self._word(stop) in SEPARATORS)
        self._supply(holes, stop, follow, isolated=self._isolated(start))

    def _matches(self, where: int, clause: int) -> bool:
        """A more deeply indented finally can be a cleanup within a helper."""
        if clause == where + 1:
            return True
        # A helper can begin on the same line as its owner. The column
        # of "where" can then be much farther right than the helper's try.
        line = self.t[where].line
        first = bisect_left(self.t, line, hi=where, key=lambda token: token.line)
        t = self.t[clause]
        return t.line > line and t.column <= self.t[first].column

    def project(self) -> None:
        where = None
        start = self.n.body
        for i in range(start, len(self.t)):
            if self.remaining < 0:
                return
            word = self._word(i)
            if word == "where":
                where = i
            elif word == "finally" and where is not None and self._matches(where, i):
                # Lean elaborates a recursive helper group before the outer result.
                holes = self._holes(where + 1, i) + self._holes(start, where)
                first = where if i == where + 1 else i
                self._supply(holes, first, i + 1, isolated=True)
                where = None
                start = i + 1
            elif word in REFINES and not contains(self.initial, self.t[i].start):
                self._refine(i)

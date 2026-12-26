"""Shared, bounded syntax for local terms and lexical binders."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Iterator
from dataclasses import dataclass, field, replace
from functools import cached_property

from .declaration_header import typed_assignment
from .local_terms import binding_separator
from .model import CLOSE, Token
from .notation import Judgments
from .records import Projection
from .recursive_layout import Body, Scope
from .syntax import BINDER_PREFIXES, FUN_ARROWS, LOCAL_BINDINGS, QUANTIFIERS, outer_indices
from .tactic_names import INTRODUCTIONS, TACTIC_NAMES, tactic_head
from .type_ascriptions import show_separator

ASSIGNMENTS = {":=", "←", "<-"}
LOCAL_NAMES = LOCAL_BINDINGS | {"obtain"}
BINDING_END = FUN_ARROWS | {":=", ";", "return", "exact", "in", "←", "<-"}
BINDERS = BINDER_PREFIXES | INTRODUCTIONS | {"|", "for", "obtain", "case", "case'"}


@dataclass
class Shadows:
    """Record when a new spelling takes over and when it goes out of scope."""

    active: dict[str, int] = field(default_factory=dict)
    pending: dict[int, list[tuple[str, int]]] = field(default_factory=dict)

    def advance(self, i: int) -> None:
        for name, stop in self.pending.pop(i, ()):
            self.active[name] = max(stop, self.active.get(name, 0))

    def record(self, name: str, i: int, start: int, end: int) -> None:
        if start <= i:
            # A shorter inner binder cannot end the enclosing binding.
            self.active[name] = max(end, self.active.get(name, 0))
        elif start < end:
            self.pending.setdefault(start, []).append((name, end))


class LocalScopes:
    def __init__(self, projection: Projection):
        self.n = projection
        self.t = projection.tokens
        # Nested, incomplete input can cause repeated visits to the same tail.
        self.initializers: dict[int, int] = {}
        self.body_ends: dict[tuple[int, int], int] = {}
        self.action_ends: dict[int, int] = {}
        self.tails: dict[tuple[int, int, bool, int], int] = {}
        self.fallbacks: set[int] = set()
        self.remaining = 8 * len(self.t) + 96

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _indent(self, i: int) -> int:
        line = self.t[i].line
        first = bisect_left(self.t, line, hi=i, key=lambda t: t.line)
        return self.t[first].column

    def _body_start(self, separator: int) -> int:
        first = separator + int(
            self._word(separator) in ASSIGNMENTS or self._word(separator) == "from"
        )
        if self._word(first) == "by" and first + 1 < len(self.t):
            first += 1
        return min(first, len(self.t) - 1)

    def body_end(self, base: int, separator: int, *, resume: int | None = None) -> int | None:
        """Only a comma following the equation body can precede another helper."""
        if (stop := self.body_ends.get((base, separator))) is not None:
            return stop
        # An inline "let rec" can be farther right than the entire next
        # line. Respect the first term or pattern before testing indentation.
        if self._word(separator) in ASSIGNMENTS and self._word(separator + 1) == "show":
            # A quantified type has its own commas. Measure the term after
            # `from` or `by`, against the binder that owns the assignment.
            split = show_separator(self.t, separator + 1, self.n.pairs)
            if split is not None:
                separator = split
        first = self._body_start(separator)
        column = min(self.t[base].column, self.t[first].column)
        body = Body(self.t[first], column)
        i = separator if resume is None else resume
        while i < len(self.t):
            self.remaining -= 1
            if self.remaining < 0:
                return None
            if body.ended(self.t, i):
                break
            i = self.n.pairs.get(i, i) + 1
        return i

    def _annotation(self, i: int) -> list[Token]:
        """Read the type of a let or binder, without crossing a delimiter."""
        j = i + 1
        while j < min(i + 96, len(self.t)) and self.t[j].kind == "ident":
            j += 1
        if self._word(j) != ":":
            return []
        first = j + 1
        j = first
        while j < len(self.t) and j - first <= 96:
            word = self._word(j)
            if word in CLOSE or word in FUN_ARROWS or word in {":=", "←", "<-", "|", ";"}:
                return self.t[first:j]
            j = self.n.pairs.get(j, j) + 1
        return []

    def _binding_signature(self, i: int) -> tuple[list[Token], list[Token], int] | None:
        """Split a local function's inputs, written result and initializer."""
        start = i - 1
        if self._word(start) in {"rec", "mut"}:
            start -= 1
        if self._word(start) not in LOCAL_BINDINGS:
            return None
        assign = binding_separator(self.t, start)
        if assign is None or assign <= i or self._word(assign) != ":=":
            return None
        head = self.t[i + 1 : assign]
        for j in outer_indices(head):
            if head[j].value == ":":
                return head[:j], head[j + 1 :], assign
        return head, [], assign

    @cached_property
    def openers(self) -> dict[int, int]:
        return {stop: start for start, stop in self.n.pairs.items()}

    def _preceding(self, first: int, i: int) -> Iterator[int]:
        """Closed argument groups cannot end or introduce the surrounding binder.

        In `let cost (n : Nat := base) (paid : True) := n`, the
        assignment inside the first parameter is invisible at `paid`.
        """
        for _ in range(96):
            if i <= first:
                return
            i -= 1
            if self._word(i) in CLOSE:
                i = self.openers.get(i, i)
                if i < first:
                    return
            yield i

    def _arm_follows(self, i: int) -> bool:
        """A vertical bar also starts the fallback of a failed do binding."""
        j = i + 1
        while j < min(len(self.t), i + 97):
            word = self._word(j)
            if word == "=>":
                return True
            if word in {
                "|",
                ";",
                ":=",
                "←",
                "<-",
                "return",
                "let",
                "by",
                "do",
                "fun",
                "λ",
                "if",
                "unless",
            }:
                break
            j = self.n.pairs.get(j, j) + 1
        return False

    def _named_rhs(self, j: int, i: int) -> bool:
        return self._word(j) == ":=" and self._word(j - 2) == "(" and self.n.pairs.get(j - 2, 0) > i

    def _named_pattern(self, first: int, assignment: int, i: int) -> int | None:
        """An argument label binds a value only on the pattern side of an arm."""
        if not self._named_rhs(assignment, i) or not self._arm_follows(i):
            return None
        for j in self._preceding(first, assignment - 2):
            word = self._word(j)
            if self._named_rhs(j, i):
                continue
            if word in BINDING_END or word in BINDERS or word == "with":
                return j if word == "|" and j not in self.fallbacks else None
        return None

    def _binding_at(self, first: int, i: int) -> int | None:
        """A parameter or pattern can introduce a new local with this spelling."""
        for j in self._preceding(first, i):
            if j in self.fallbacks:
                break
            v = self.t[j].value
            if v == "in" and self._word(i + 1) == "in":
                # The second loop variable in "for a in xs, b in ys".
                continue
            if v == "with":
                return self._rcases(first, j)
            if v in BINDING_END:
                return self._named_pattern(first, j, i)
            if v in BINDERS:
                if v in TACTIC_NAMES and not tactic_head(self.t, j):
                    continue
                if v in {"mut", "rec"} and self._word(j - 1) == "let":
                    return j - 1
                return j
        return None

    def _rcases(self, first: int, split: int) -> int | None:
        """In 'rcases term with pattern', only the pattern introduces names."""
        for j in range(split - 1, max(first, split - 96) - 1, -1):
            word = self._word(j)
            if word == "rcases" and tactic_head(self.t, j):
                return j
            if word in FUN_ARROWS or word in {
                "match",
                "match?",
                "cases",
                "induction",
                "with",
                ";",
                ":=",
            }:
                return None
        return None

    def _statement(self, start: int) -> bool:
        """A do or tactic declaration is visible in later statements.

        A let inside an expression (for example the right side of a
        statement) is instead scoped by that expression's terminator.
        """
        previous = self._word(start - 1)
        if previous in {"by", "do", "{", "·", ";", "<;>"}:
            return True
        if previous in {":=", "←", "(", "return", "exact", "from"}:
            return False
        return (
            self.t[start].line > self.t[start - 1].line
            or previous in FUN_ARROWS
            or previous in {"then", "else"}
        )

    def _after_initializer(self, binder: int, i: int, end: int) -> int:
        if binder in self.initializers:
            return self.initializers[binder]
        header = self.t[binder + 1 : min(end, binder + 97)]
        for pos in outer_indices(header):
            v = header[pos].value
            if v in LOCAL_BINDINGS:
                # The initializer still sees an outer name. Follow its
                # complete type, including any lets, to the real assignment.
                actual = typed_assignment(header, pos, monadic=True)
                if actual is None:
                    break
            elif v in ASSIGNMENTS:
                actual = pos
            elif v in FUN_ARROWS or v in {"|", ";"}:
                break
            else:
                continue
            stop = self.body_end(binder, binder + 1 + actual)
            if stop is not None:
                self.initializers[binder] = stop
                return stop
            break
        return i

    def _let_name(self, binder: int, i: int) -> bool:
        first = self._word(binder + 1)
        if first in {"mut", "rec"}:
            return i == binder + 2
        # A local function's own parameters have only its body as scope.
        return i == binder + 1 or first in {"some", "⟨", "(", ".", "[", "Except.ok", "Except.error"}

    def _parameter_start(self, binder: int, i: int) -> int:
        """The type in (p : p) still refers to the earlier name."""
        first = i - 1
        while first > binder and self.t[first].kind == "ident" and i - first < 96:
            first -= 1
        if first <= binder or first not in self.n.pairs:
            return i
        last = self.n.pairs[first]
        if self._word(first) not in {"(", "{", "[", "⦃"} or not i < last <= i + 96:
            return i
        j = i + 1
        while j < last and self.t[j].kind == "ident":
            j += 1
        return last + 1 if self._word(j) == ":" else i

    def shadow(self, binder: int, i: int, end: int) -> tuple[int, int]:
        if self._word(binder) not in LOCAL_NAMES or not self._let_name(binder, i):
            return self._parameter_start(binder, i), self._shadow_end(binder, i, end)
        if self._word(binder - 1) in {"if", "unless"}:
            # "if let some f := ... then ... else ..." binds f only on success.
            split = self._scope_end(binder + 1, i, end, Scope(0))
            if self._word(split) == "then":
                return split + 1, self._scope_end(split + 1, split, end, Scope(0))
        # The initializer sees the outer name. In a do pattern so does
        # the entire fallback "let some f := ... | return ...".
        first = self._after_initializer(binder, i, end)
        if first <= i:
            return i, self._shadow_end(binder, i, end)
        first, stop = self.continuation(binder, first, end)
        return (i if self._word(binder + 1) == "rec" else first), stop

    def initializer_limits(self) -> dict[int, int]:
        """A binder, open or shown value ends no later than its enclosing initializer.

        A nested lambda can have an indented body or share its line with
        the next outer statement. Track enclosing initializers independently
        of their layout. Each end is pushed and popped at most once.
        """
        limits: dict[int, int] = {}
        active: list[int] = []
        for i in range(self.n.body, len(self.t)):
            term = self._word(i) in {"open", "show"}
            if not term and (
                self._word(i) not in LOCAL_NAMES or self._word(i - 1) in {"if", "unless"}
            ):
                continue
            while active and active[-1] <= i:
                active.pop()
            if active:
                limits[i] = active[-1]
            if term:
                continue
            stop = self._after_initializer(i, i, len(self.t))
            if i < stop:
                active.append(min(stop, active[-1]) if active else stop)
        return limits

    def continuation(self, binder: int, first: int, end: int) -> tuple[int, int]:
        """A chain of adjacent lets can share a stop at the same layout depth.

        Compute it while visiting locals in reverse. Reuse it for shadowing
        too, including a new binding whose type was left out or changed.
        """
        if bounds := self.n.type_scopes.continuation(binder):
            # An alias in a local signature ends before its value.
            return bounds[0], min(end, bounds[1])
        first += int(self._word(first) == ";")
        end = min(end, self.n.initializer_limits.get(binder, end))
        if binder in self.action_ends:
            return first, min(end, self.action_ends[binder])
        indent = self._indent(binder)
        # After a semicolon, adjacent statements can resume at the
        # containing line's indentation, within the same initializer.
        inline = self.t[binder].column > indent and self._word(binder - 1) != ";"
        column = indent + int(inline)
        block = self._statement(binder)
        stop = self.tails.get((binder, column, block, end))
        if stop is None:
            stop = self.tails.get((first, column, block, end))
        if stop is None:
            stop = self._scope_end(first, first - 1, end, Scope(column, block=block))
        self.tails[binder, column, block, end] = stop
        return first, stop

    def _legacy_body(self, start: int) -> int:
        """Older sources use `λ x y, term`. A comma inside a pattern is different."""
        if self._word(start) == "λ":
            for j in range(start + 1, min(len(self.t), start + 97)):
                if self._word(j) == "," and j > start + 1:
                    return j + 1
                if self.t[j].kind != "ident" and self._word(j) != "_":
                    break
        return 0

    def _shadow_end(self, binder: int, i: int, end: int) -> int:
        """A lambda owns indented lines and nested let continuations."""
        kind = self.t[binder].value
        local = kind in LOCAL_NAMES and i == binder + 1
        indent = self._indent(binder)
        statement = kind in INTRODUCTIONS or kind == "rcases"
        own_line = statement and self.t[binder].column == indent
        minimum = indent + int(not local and not own_line)
        if kind in {"fun", "λ"} and self._word(i) in FUN_ARROWS and i + 1 < end:
            # The last argument can begin after other arguments on a
            # continuation line. Its body can align with that line.
            minimum = min(minimum, self.t[i + 1].column)
        scope = Scope(
            minimum,
            pending=int(local),
            block=statement,
            pattern=kind in {"|", "for"},
        )
        return self._scope_end(self._legacy_body(binder) or binder + 1, i, end, scope)

    def _scope_end(
        self, j: int, i: int, end: int, scope: Scope, notation: Judgments | None = None
    ) -> int:
        # Resolve scoped atoms as we walk. Marking the entire tail before
        # finding the boundary could change the grammar of a sibling.
        stop = j
        while j < end:
            self.remaining -= 1
            if self.remaining < 0:
                return end
            token = self.t[j]
            if notation and j >= stop:
                stop = notation.joint_end(self.t, j)
            if j < stop and token.value in QUANTIFIERS:
                token = replace(token, operator_part=True)
            if j > i and scope.ended(token, self._word(j - 1)):
                break
            j = self.n.pairs.get(j, j) + 1
        return j

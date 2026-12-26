"""Token boundaries for local declarations, their bodies and their uses."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from typing import NamedTuple

from .model import CLOSE, Token
from .syntax import LOCAL_BINDINGS, QUANTIFIERS
from .term_starts import starts_term

RECURSION_HINTS = {"decreasing_by", "termination_by", "termination_by?", "monotonicity_by"}
RESULT_TAIL = RECURSION_HINTS | {"where"}

# In the core library these are alternatives of tactics. Unlike match
# patterns, their bodies start immediately after the vertical bar.
CHOICES = {"first", "solve", "first_par", "attempt_all", "attempt_all_par"}
# Tactic sequences admitted by Init/Tactics and Init/TacticsExtra. A binder
# following a colon still uses the term grammar even inside a tactic block.
TACTIC_SEQUENCES = {
    "|",
    ";",
    "=>",
    "try",
    "focus",
    "all_goals",
    "any_goals",
    "repeat",
    "repeat'",
    "repeat1'",
    "iterate",
    "fail_if_success",
    "show_term",
    "classical",
    "with_reducible",
    "with_reducible_and_instances",
    "with_implicit",
    "with_unfolding_all",
    "with_unfolding_none",
}
NEEDS_TERM = LOCAL_BINDINGS | {
    "by",
    "from",
    "then",
    "else",
    "with",
    "if",
    "bif",
    "match",
    "match?",
    "match_expr",
    "fun",
    "λ",
    "show",
    "do",
    "return",
    "unless",
    "in",
    "for",
    "where",
}
END_SYMBOLS = set(CLOSE) | {"..", "?", "!", "∅", "⊤", "⊥", "›", "¹", "⋯"}


def term_break(tokens: list[Token], i: int) -> bool:
    """A newline can separate two terms only at a complete expression.

    Lean's argument parser requires indentation, but a trailing operator
    can wrap in either direction. In 'let x := 1 +\n2; body' the 2 still
    belongs to the initializer, regardless of the operator's precedence.
    """
    previous = tokens[i - 1]
    if previous.value in NEEDS_TERM:
        return False
    if previous.kind == "symbol" and previous.value not in END_SYMBOLS:
        return False
    return starts_term(tokens, i)


@dataclass
class BinderCommas:
    """A quantifier owns its binder comma, never a sibling in a product."""

    count: int = 0

    def consumes(self, token: Token) -> bool:
        word = token.value
        if word in QUANTIFIERS and not token.operator_part:
            self.count += 1
        if word == "," and self.count:
            self.count -= 1
            return True
        return False


@dataclass
class Body:
    """One member's outer terms. Balanced expressions are skipped as units."""

    first: Token
    column: int
    pattern: bool = False
    tactic: Scope | None = None
    pending: int = 0
    binders: BinderCommas = field(default_factory=BinderCommas)

    def line_ends(self, tokens: list[Token], i: int) -> bool:
        previous, t = tokens[i - 1], tokens[i]
        if t.line <= self.first.line or t.line == previous.line:
            return False
        # Branches and incomplete terms continue across a line break, even
        # when the first line also holds the surrounding definition.
        if t.value in {"|", "termination_by", "decreasing_by"}:
            self.column = min(self.column, t.column)
            return False
        if not term_break(tokens, i):
            return False
        if self.pending and t.column <= previous.column:
            self.pending -= 1
            return False
        return t.column <= self.column

    def _in_tactic(self, t: Token, previous: Token) -> bool:
        # Unbraced tactics own their semicolons. A match or conditional
        # inside a tactic owns its alternatives. An alternative in the
        # surrounding term, on the other hand, ends the tactic.
        if self.tactic is None:
            return False
        if not self.tactic.ended(t, previous.value):
            return True
        self.tactic = None
        return False

    def _term_ends(self, v: str, previous: str, following: str) -> bool:
        if v in {"|", "match", "match?"}:
            self.pattern = True
        elif v in {":=", "=>"}:
            self.pattern = False
        elif v in {"by", "do", "decreasing_by", "monotonicity_by"} and following != "{":
            self.tactic = Scope(0, block=True)
        elif v in LOCAL_BINDINGS and previous not in {"if", "unless"}:
            self.pending += 1
        elif v == ";":
            if not self.pending:
                return True
            self.pending -= 1
        return v == "," and not self.pattern and not self.pending

    def ended(self, tokens: list[Token], i: int) -> bool:
        previous, t = tokens[i - 1], tokens[i]
        if t.value in CLOSE or self.line_ends(tokens, i):
            return True
        if self._in_tactic(t, previous) or self.binders.consumes(t):
            return False
        following = tokens[i + 1].value if i + 1 < len(tokens) else ""
        return self._term_ends(t.value, previous.value, following)


@dataclass
class Scope:
    """A continuation or binder ends at a delimiter belonging to its parent.

    Only ungrouped tokens are fed to this scanner. A comma in a match
    discriminant or pattern, a nested conditional and a local let each
    own their respective separators.
    """

    indent: int
    pending: int = 0
    block: bool = False
    conditions: int = 0
    pattern: bool = False
    next_arm: bool = False
    arms: list[tuple[Token, bool]] = field(default_factory=list)
    nested: Token | None = None
    fallback: Token | None = None
    binders: BinderCommas = field(default_factory=BinderCommas)
    witnesses: Token | None = None

    def _alternative(self, t: Token, previous: str) -> bool:
        # An inner match may start on the same line as its enclosing
        # alternative. Dedenting back to the parent closes its arm list.
        choice = previous in CHOICES and (self.block or self.nested is not None)
        if self.next_arm or choice or previous in {"fun", "λ"}:
            self.next_arm = False
            self.arms.append((t, not choice))
        while self.arms:
            anchor, pattern = self.arms[-1]
            if t.line == anchor.line or t.column >= anchor.column:
                self.pattern = pattern
                return False
            self.arms.pop()
        # A failed pattern binding in a do block has its own fallback
        # branch, such as "let some x := item | return default".
        if self.fallback is None:
            return True
        self.fallback = None
        return False

    def _blocks(self, t: Token, previous: str) -> None:
        # A tactic or a do block inside a lambda still owns its statement
        # separators. Paired braces are already skipped by the caller.
        if self.nested and t.line > self.nested.line and t.column < self.nested.column:
            self.nested = None
        if not self.nested and previous in {"do", "by"} and t.value != "{":
            self.nested = t
        self._local_pattern(t)

    def _local_pattern(self, t: Token) -> None:
        if self.fallback and t.line > self.fallback.line and t.column <= self.fallback.column:
            self.fallback = None
        if t.value == "let" and (self.block or self.nested):
            self.fallback = t
        if t.value in {";", "rec"}:
            self.fallback = None

    def _witnesses(self, t: Token, previous: str) -> bool:
        """`by exists a, b` owns the list of witnesses until the tactic ends.

        A following statement may return a component of an enclosing
        tuple. Its comma belongs to that tuple. In a type (`: exists i,
        ...`) the binder still consumes exactly one comma.
        """
        start = self.witnesses
        if start and (
            t.value in {";", "|", "<;>"} or (t.line > start.line and t.column <= start.column)
        ):
            self.witnesses = None
        if t.value == "exists" and not t.operator_part and self._tactic_start(t, previous):
            self.witnesses = t
            return True
        return t.value == "," and self.witnesses is not None

    def _tactic_start(self, t: Token, previous: str) -> bool:
        if previous in {"by", "<;>", "·"}:
            return True
        if not (self.block or self.nested):
            return False
        # iterate can also take an explicit step count before its tactic.
        if previous in TACTIC_SEQUENCES or previous.isdecimal():
            return True
        first = self.nested
        return first is not None and t.line > first.line and t.column == first.column

    def _delimiter(self, v: str) -> bool:
        if v == ",":
            return not self.pattern
        if v == ";" and not self.block and self.nested is None:
            if not self.pending:
                return True
            self.pending -= 1
        elif v == "else":
            if not self.conditions:
                return True
            self.conditions -= 1
        elif v == "then":
            return not self.conditions
        return False

    def ended(self, t: Token, previous: str) -> bool:
        v = t.value
        if v in CLOSE or t.column < self.indent:
            return True
        self._blocks(t, previous)
        if v == "|":
            return self._alternative(t, previous)
        self._observe(v)
        if self._witnesses(t, previous):
            return False
        return not self.binders.consumes(t) and self._delimiter(v)

    def _observe(self, v: str) -> None:
        if v in {"match", "match?", "cases", "induction", "case", "case'"}:
            self.next_arm = self.pattern = True
        elif v == "for":
            self.pattern = True
        elif v in {"=>", "do"}:
            self.pattern = False
        elif v in {"if", "bif", "unless"}:
            self.conditions += 1
        elif v in LOCAL_BINDINGS:
            self.pending += 1
            # A local function can start its equations with a pipe,
            # without an intervening assignment or match.
            self.next_arm = True
        elif v in {":=", "←", "<-"}:
            self.next_arm = False


MATCH_HEADS = {"match", "match?", "match_expr"}


def match_separator(tokens: list[Token], outer: Iterator[int]) -> int | None:
    """Consume through the outer `with`. A discriminant may itself start a match."""
    pending = 0
    for i in outer:
        word = tokens[i].value
        if word in MATCH_HEADS:
            pending += 1
        elif word == "with":
            pending -= 1
            if not pending:
                return i
    return None


class MatchRow(NamedTuple):
    bar: int
    arrow: int
    end: int
    arity: int


def match_rows(tokens: list[Token], outer: Iterator[int], end: int) -> Iterator[MatchRow]:
    """Read aligned rows after `with` or in equations, including shared results.

    A row with arrow == end shares the next result. Bars inside a returned
    match, tactic or pattern lambda belong to that expression.
    """
    bar = arrow = None
    count = 0
    scope = Scope(0, block=True)
    for i in outer:
        t = tokens[i]
        if arrow is not None and (not scope.ended(t, tokens[i - 1].value) or t.value != "|"):
            continue
        if t.value == "|":
            if bar is not None:
                yield MatchRow(bar, i if arrow is None else arrow, i, count)
            bar, arrow, count = i, None, 1
        elif t.value == ",":
            count += 1
        elif t.value == "=>":
            arrow = i
            scope = Scope(0, block=True)
    if bar is not None and arrow is not None:
        yield MatchRow(bar, arrow, end, count)

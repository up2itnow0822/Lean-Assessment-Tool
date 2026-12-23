"""Token boundaries for local declarations, their bodies and their uses."""

from __future__ import annotations

from dataclasses import dataclass, field

from .lexer import CLOSE
from .model import Token
from .syntax import LOCAL_BINDINGS


@dataclass
class Body:
    """One member's outer terms. Balanced expressions are skipped as units."""

    first: Token
    column: int
    pattern: bool = False
    tactic: Scope | None = None
    pending: int = 0

    def line_ends(self, t: Token, previous: Token) -> bool:
        if t.line <= self.first.line or t.line == previous.line:
            return False
        # Branches and incomplete terms continue across a line break, even
        # when the first line also holds the surrounding definition.
        if previous.value in {":=", "=>", "by", "from", "then", "else", "with", ";"}:
            return False
        if t.value in {"else", "then", "with"}:
            return False
        if t.value in {"|", "termination_by", "decreasing_by"}:
            self.column = min(self.column, t.column)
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

    def _term_ends(self, v: str, following: str) -> bool:
        if v in {"|", "match", "match?"}:
            self.pattern = True
        elif v in {":=", "=>"}:
            self.pattern = False
        elif v in {"by", "do"} and following != "{":
            self.tactic = Scope(0, block=True)
        elif v in LOCAL_BINDINGS:
            self.pending += 1
        elif v == ";":
            if not self.pending:
                return True
            self.pending -= 1
        return v == "," and not self.pattern and not self.pending

    def ended(self, t: Token, previous: Token, following: str) -> bool:
        if t.value in CLOSE or self.line_ends(t, previous):
            return True
        if self._in_tactic(t, previous):
            return False
        return self._term_ends(t.value, following)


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
    arms: list[Token] = field(default_factory=list)

    def _alternative(self, t: Token) -> bool:
        # An inner match may start on the same line as its enclosing
        # alternative. Dedenting back to the parent closes its arm list.
        self.pattern = True
        if self.next_arm:
            self.next_arm = False
            self.arms.append(t)
        while self.arms and t.line > self.arms[-1].line and t.column < self.arms[-1].column:
            self.arms.pop()
        return not self.arms

    def _delimiter(self, v: str) -> bool:
        if v == ",":
            return not self.pattern
        if v == ";" and not self.block:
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
        if v == "|":
            if previous in {"fun", "λ"}:
                self.next_arm = True
            return self._alternative(t)
        if v in {"match", "match?", "cases", "induction"}:
            self.next_arm = self.pattern = True
        elif v == "=>":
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
        return self._delimiter(v)

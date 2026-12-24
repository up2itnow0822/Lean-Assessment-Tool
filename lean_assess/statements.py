"""Indentation of actions in Lean's do sequences, including inline first actions."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass

from .lexer import CLOSE
from .model import Token

# Lean.Parser.Term.doIf and doMatch take doSeq on each branch.
# An if, match or lambda inside a term (e.g. after := or return)
# instead takes another term. Its first token does not set an indent.
CLAUSES = {"then", "else", "catch", "finally", "|", "with"}
BIND = {"←", "<-"}
LET = {"let", "let_expr"}
ASSIGN = BIND | {":="}
MATCH = {"match", "match?", "match_expr"}
BRANCH_PATTERNS = MATCH | {"with", "by", "fun", "λ", "do", "try"}
ARMS = MATCH | {"catch"}


@dataclass(slots=True)
class Sequence:
    depth: int
    column: int
    opening: str
    action: str = ""
    conditions: int = 0
    fallback: bool = False

    def start(self, word: str) -> bool:
        """Only a do element can introduce an action block without 'do'."""
        self.action = word
        self.conditions = 0
        return word in {"try", "repeat"}

    def _let_else(self, word: str) -> bool:
        # A pattern let can have a failure action, as in
        # "let some x := candidate | exit". Exclude bars owned by
        # an initializer's own match, tactics or pattern lambda.
        if self.action in LET and word in ASSIGN:
            self.fallback = True
        elif word == "|" and self.fallback:
            self.fallback = False
            return True
        return False

    def branch(self, word: str) -> bool:
        if self._let_else(word):
            return True
        if word in {"if", "bif"}:
            self.conditions += 1
        if self.conditions:
            if word == "else":
                self.conditions -= 1
            return False
        if word in {"then", "else"}:
            return self.action == "if"
        if word == "catch" and self.action == "try":
            self.action = "catch"
        if word == "finally":
            return self.action in {"catch", "try"}
        return word == "=>" and self.action in ARMS

    def ends(self, t: Token, depth: int, newline: bool) -> bool:
        if depth != self.depth:
            return depth < self.depth
        if newline and t.column < self.column:
            return True
        # The next branch can also start on the same physical line.
        if t.value == "else" and not self.conditions:
            return self.opening == "then" and self.action != "if"
        return self.opening == "try" and t.value in {"catch", "finally"}

    def observe(self, t: Token, previous: str, new: bool, newline: bool) -> tuple[bool, bool]:
        """Distinguish a sibling statement from the right side of a bind."""
        aligned = newline and t.column == self.column and t.value not in CLAUSES
        first = new or aligned or previous == ";"
        if first or t.value in BRANCH_PATTERNS:
            self.fallback = False
        if first or previous in BIND:
            return first, self.start(t.value)
        return first, self.branch(t.value)


def statements(
    tokens: list[Token], pairs: dict[int, int], first: int
) -> Iterator[tuple[int, int, bool]]:
    """Yield the token, enclosing statement column and whether it starts an action."""
    blocks: list[Sequence] = []
    depth = 0
    opens = False
    for i in range(first, len(tokens)):
        t = tokens[i]
        depth -= int(t.value in CLOSE)
        previous = tokens[i - 1].value if i else ""
        newline = i > first and t.line > tokens[i - 1].line
        while blocks and blocks[-1].ends(t, depth, newline):
            blocks.pop()
        new = (previous == "do" or opens) and t.value != "{"
        if new:
            blocks.append(Sequence(depth, t.column, previous))
        opens = False
        if blocks and depth == blocks[-1].depth:
            block = blocks[-1]
            start, opens = block.observe(t, previous, new, newline)
            yield i, block.column, start
        depth += int(i in pairs)

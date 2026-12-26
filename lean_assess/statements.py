"""Indentation of actions in Lean's do sequences, including inline first actions."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field

from .lexer import CLOSE
from .model import Span, Token
from .recursive_layout import CHOICES, term_break
from .syntax import LOCAL_BINDINGS

# Lean.Parser.Term.doIf and doMatch take doSeq on each branch.
# An if, match or lambda inside a term (e.g. after := or return)
# instead takes another term. Its first token does not set an indent.
BIND = {"←", "<-"}
LET = {"let", "let_expr"}
ASSIGN = BIND | {":="}
MATCH = {"match", "match?", "match_expr"}
PATTERNS = {"with", "fun", "λ"}
ARMS = MATCH | {"catch"}


@dataclass(slots=True)
class Initializers:
    """Pending inner term bindings, each with a single continuation."""

    nested: list[Token] = field(default_factory=list)

    def separator(self, t: Token, previous: str, split: bool) -> bool:
        """Return true only for an action separator, never for an inner let."""
        if previous == ";":
            if not self.nested:
                return True
            self.nested.pop()
        elif self.nested and split and t.column <= self.nested[-1].column:
            # A continuation that starts on another line needs no semicolon.
            self.nested.pop()
        return False

    def observe(self, t: Token, previous: str) -> None:
        if t.value in LOCAL_BINDINGS and previous not in {"if", "unless"}:
            self.nested.append(t)


@dataclass(slots=True)
class Sequence:
    depth: int
    column: int
    opening: str
    stop: int
    action: str = ""
    conditions: int = 0
    fallback: bool = False
    terms: Initializers = field(default_factory=Initializers)
    tactic: int = 0
    choice: bool = False
    arms: list[Token] = field(default_factory=list)

    def start(self, word: str) -> bool:
        """Only a do element can introduce an action block without 'do'."""
        self.action = word
        self.conditions = 0
        self.terms.nested.clear()
        self.tactic = 0
        self.choice = False
        self.arms.clear()
        return word in {"try", "repeat"}

    def _owns_bar(self, t: Token, previous: str) -> bool:
        """Look through nested actions to the matching pattern or failure branch."""
        while self.arms and t.line > self.arms[-1].line and t.column < self.arms[-1].column:
            self.arms.pop()
        if (
            previous in PATTERNS
            or self.choice
            or (self.action in LET and not self.fallback and not self.arms)
        ):
            self.arms.append(t)
        return bool(self.arms) or self.fallback

    def _tactic(self, t: Token, previous: str, newline: bool) -> None:
        """The identifier 'first' owns bars only when it starts a tactic."""
        if previous == "by":
            self.tactic = t.column
        elif newline and t.column < self.tactic:
            self.tactic = 0
        start = previous in {"by", ";", "<;>", "·", "|", "=>"} or (
            newline and t.column == self.tactic
        )
        self.choice = bool(self.tactic) and start and t.value in CHOICES

    def _let_else(self, word: str) -> bool:
        # A pattern let can have a failure action, as in
        # "let some x := candidate | exit". Exclude bars owned by
        # an initializer's own match, tactics or pattern lambda.
        if self.action in LET and word in ASSIGN:
            self.fallback = True
        elif word == "|" and self.fallback and not self.arms:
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

    def ends(self, t: Token, depth: int, newline: bool, previous: str) -> bool:
        if depth != self.depth:
            return depth < self.depth
        if newline and t.column < self.column:
            return True
        if t.value == "|":
            return not self._owns_bar(t, previous)
        # The next branch can also start on the same physical line.
        if t.value == "else" and not self.conditions:
            return self.opening == "then" and self.action != "if"
        return self.opening == "try" and t.value in {"catch", "finally"}

    def observe(self, tokens: list[Token], i: int, new: bool, newline: bool) -> tuple[bool, bool]:
        """Distinguish a sibling statement from the right side of a bind."""
        previous, t = tokens[i - 1].value, tokens[i]
        split = newline and term_break(tokens, i)
        aligned = split and t.column == self.column
        first = new or aligned or self.terms.separator(t, previous, split)
        if first:
            self.fallback = False
        if first or previous in BIND:
            return first, self.start(t.value)
        self._tactic(t, previous, newline)
        self.terms.observe(t, previous)
        return first, self.branch(t.value)


def statements(
    tokens: list[Token],
    pairs: dict[int, int],
    first: int,
    stop: int | None = None,
    *,
    braced: bool = False,
) -> Iterator[tuple[int, Sequence, bool]]:
    """A sequence's final stop is known after this traversal completes."""
    blocks: list[Sequence] = []
    depth = 0
    opens = braced
    limit = len(tokens) if stop is None else stop
    for i in range(first, limit):
        t = tokens[i]
        depth -= int(t.value in CLOSE)
        previous = tokens[i - 1].value if i else ""
        newline = i > first and t.line > tokens[i - 1].line
        while blocks and blocks[-1].ends(t, depth, newline, previous):
            blocks.pop().stop = i
        new = (previous == "do" or opens) and t.value != "{"
        if new:
            blocks.append(Sequence(depth, t.column, previous, limit))
        opens = False
        if blocks and depth == blocks[-1].depth:
            block = blocks[-1]
            start, opens = block.observe(tokens, i, new, newline)
            yield i, block, start
        depth += int(i in pairs)


def last_action(tokens: list[Token], pairs: dict[int, int], first: int, end: int) -> Span | None:
    """Find the final action at this level, skipping any inner do blocks."""
    braced = first + 1 < end and tokens[first + 1].value == "{" and pairs.get(first + 1) == end - 1
    if braced:
        first, end = first + 2, end - 1
    outer = None
    last = None
    for i, block, start in statements(tokens, pairs, first, end, braced=braced):
        if outer is None:
            outer = block
        if start and block is outer:
            last = i
    return (last, end) if last is not None else None

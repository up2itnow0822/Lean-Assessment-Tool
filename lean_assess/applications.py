"""Bounded argument parsing for applications of explicitly typed functions."""

from __future__ import annotations

from dataclasses import dataclass, field

from .local_scopes import LocalScopes
from .model import Span
from .names import Parameters
from .records import Projection
from .recursive_layout import Scope

# A name passed to a function is not an application head. In "map f xs",
# for example, xs belongs to map even if the parameter f expects a proof.
HEAD = {"(", "⟨", "[", ",", ";", ":=", "=>", "return", "exact", "then", "else", "<|", "←"}
HEAD |= {"+", "-", "*", "/", "%", "++", "==", "!=", "&&", "||", ">", "<", "≥", "≤"}
HEAD |= {"|||", "&&&", "^^^", "<<<", ">>>", "^"}
HEAD |= {"if", "bif", "unless", "match", "match?", "from", "while", "in", "do", "refine"}
HEAD |= {"<-", "|>", "$", "!", "¬", "=", "≠", ">=", "<=", "∧", "∨", "∈", "::"}
STOP = {"by", "do", "if", "then", "else", "fun", "λ", "match", "with", "let", "have"}


@dataclass
class Supplied:
    """A single application group. Lean fills named positions before positional ones."""

    ordinary: list[Span] = field(default_factory=list)
    named: dict[str, Span] = field(default_factory=dict)

    def bind(self, inputs: Parameters, explicit: bool, target: Projection) -> Parameters:
        supplied = []
        names = self.named.copy()
        remaining = []
        position = 0
        for p in inputs:
            if p.name in names:
                supplied.append((p, names.pop(p.name)))
            elif (explicit or not p.implicit) and position < len(self.ordinary):
                supplied.append((p, self.ordinary[position]))
                position += 1
            else:
                remaining.append(p)
        if names:
            return ()
        if self.named:
            target.reorder([span for _, span in supplied])
        for p, (a, b) in supplied:
            if p.proof is not None:
                target.argument(a, b, p.proof)
        return tuple(remaining)


@dataclass(frozen=True, slots=True)
class Signature:
    """The ordinary argument positions in one explicitly typed call."""

    inputs: Parameters
    proves: bool = False


BOUNDARY = {
    ":=",
    "=>",
    "←",
    "<-",
    "<|",
    "$",
    "then",
    "else",
    "match",
    "if",
    "unless",
    "while",
    "in",
    "from",
    "do",
    "return",
    "exact",
    "(",
    "[",
    "⟨",
    ",",
    ";",
    "|",
    ":",
}


class Applications(LocalScopes):
    def __init__(self, projection: Projection):
        super().__init__(projection)
        self.continuations: set[int] = set()
        self.do_indent: dict[int, int] = {}
        self.openers: dict[int, int] = {}

    def _limit(self, first: int, end: int) -> int:
        if first >= end or self.t[first].value in STOP:
            return first
        if first in self.n.pairs:
            if self._word(first) == "(" and self._word(first + 2) == ":=":  # named argument
                return first
            close = self.n.pairs[first]
            return self._postfix(close + 1, end) if close < end else first
        if self._word(first) == "#" and self._word(first + 1) in {"[", "{"}:
            close = self.n.pairs.get(first + 1, end)
            return self._postfix(close + 1, end) if close < end else first
        if self.t[first].kind in {"ident", "literal", "number"}:
            return self._postfix(first + 1, end)
        return self._prefixed(first, end)

    def _prefixed(self, first: int, end: int) -> int:
        """Keep a named goal or prefixed atom together as one argument."""
        if first + 1 >= end:
            return first
        op, arg = self.t[first], self.t[first + 1]
        if op.end != arg.start:
            return first
        if op.value in {".", "?", "@"} and arg.kind == "ident":
            return self._postfix(first + 2, end)
        if op.value == "-" and arg.kind == "number":
            return self._postfix(first + 2, end)
        return first

    def _postfix(self, stop: int, end: int) -> int:
        """A projection or subscript completes the current argument."""
        while stop < end and self.t[stop].start == self.t[stop - 1].end:
            if (
                self._word(stop) == "."
                and stop + 1 < end
                and self.t[stop + 1].kind in {"ident", "number"}
            ):
                stop += 2
            elif self._word(stop) == "[" and self.n.pairs.get(stop, end) < end:
                stop = self.n.pairs[stop] + 1
                if stop < end and self._word(stop) in {"?", "!"}:
                    stop += 1
            else:
                break
        return stop

    def _head(self, first: int, i: int) -> bool:
        if i > first and self._word(i - 1) == "@":
            i -= 1
        if i == first or i in self.continuations or self._word(i - 1) in HEAD:
            return True
        # "if h : cond" and "match h : discr" introduce a label.
        return self._word(i - 1) == ":" and self._word(i - 3) in {
            "if",
            "match",
            "while",
            "unless",
            ",",
        }

    def _unwrap(self, first: int, left: int, i: int) -> tuple[int, int] | None:
        # In "(f p) x", x belongs to f. In "use (f p) x" it belongs
        # to use. Only unwrap an expression in a function position.
        while left > first and self.n.pairs.get(left - 1) == i and self._word(left - 1) == "(":
            left -= 1
            i += 1
            if not self._head(first, left):
                return None
        return left, i

    def _operand(self, first: int, end: int, indent: int) -> int:
        """A right pipe takes one full term, stopping at the parent's delimiter."""
        scope = Scope(indent + 1)
        i = first
        while i < end:
            self.remaining -= 1
            if self.remaining < 0:
                return first
            t = self.t[i]
            if t.value in {"with", "do"} and not (scope.next_arm or scope.pattern) and i > first:
                break
            if scope.ended(t, self._word(i - 1)):
                break
            i = self.n.pairs.get(i, i) + 1
        return i

    def _left_operand(self, first: int, pipe: int) -> int:
        """Include preceding applications in a left-associative pipeline."""
        if not self.openers and self.n.pairs:
            self.openers = {stop: start for start, stop in self.n.pairs.items()}
        i = pipe
        while i > first:
            self.remaining -= 1
            if self.remaining < 0:
                return pipe
            if i != pipe and i in self.continuations:
                break
            if self._word(i - 1) in BOUNDARY:
                break
            i = self.openers.get(i - 1, i - 1)
        return max(first, i)

    def _proof_call(self, start: int, stop: int) -> None:
        # A surrounding pair with other terms, as in (cert x, n), is
        # part of the program. Only widen over exact parentheses.
        while self.n.pairs.get(start - 1) == stop and self._word(start - 1) == "(":
            start -= 1
            stop += 1
        self.n.hide(start, stop)

    def _forwarded(
        self, first: int, left: int, right: int, proof: bool | None, proves: bool
    ) -> None:
        pipe = left - 1
        if pipe <= first or self._word(pipe) != "|>":
            return
        start = self._left_operand(first, pipe)
        if proves and start < pipe:
            self._proof_call(start, right)
        elif proof is not None:
            self.n.argument(start, pipe, proof)

    def _new_line(self, i: int, line: int, indent: int) -> bool:
        t = self.t[i]
        return t.line > line and (i in self.continuations or t.column <= indent)

    def _apply(self, first: int, name: int, end: int, signature: Signature) -> None:
        head = self.t[name]
        indent = self._indent(name)
        if head.column == indent:
            indent -= 1
        # A "do" block can start with an action on the same line.
        # Its siblings align with that action, even after "Id.run do".
        indent = max(indent, self.do_indent.get(name, 0))
        i = name + 1
        left = name - int(name > first and self._word(name - 1) == "@")
        for param in signature.inputs:
            proof = param.proof
            bounds = self._unwrap(first, left, i)
            if bounds is None:
                return
            left, right = bounds
            pipe = self._word(right) in {"<|", "$"}
            i = right + int(pipe)
            last = pipe or self._word(i) == "do"
            stop = self._operand(i, end, indent) if last else self._limit(i, end)
            if i == stop or self._new_line(i, head.line, indent):
                self._forwarded(first, left, right, proof, signature.proves)
                return
            if signature.proves:
                self._proof_call(left, stop)
            elif proof is not None:
                self.n.argument(i, stop, proof)
            if last:
                return
            i = stop

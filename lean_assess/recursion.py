"""Separate proof helpers from executable members of Lean local recursive groups."""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass

from .identifiers import canonical
from .lexer import CLOSE
from .model import Semantic, Token
from .prop_types import proof_value
from .records import Projection
from .syntax import BINDER_PREFIXES, LOCAL_BINDINGS, outer_indices


@dataclass(frozen=True)
class Member:
    first: int
    name: int
    end: int
    proof: bool
    separator: int | None = None


def _header(tokens: list[Token], first: int) -> tuple[int, int] | None:
    """A colon inside a parameter group does not introduce the return type."""
    head = tokens[first : first + 97]
    colon = None
    for j in outer_indices(head):
        v = head[j].value
        if v in {";", "let", "have", "=>"}:
            return None
        if v == ":" and colon is None:
            colon = first + j + 1
        if v in {":=", "|"}:
            return colon or first + j, first + j
    return None


def _boundary(t: Token, base: Token) -> bool:
    return t.value in CLOSE or (t.line > base.line and t.column <= base.column)


def _out_of_scope(t: Token, base: Token) -> bool:
    # Equal indentation can still belong to the same do or tactic sequence.
    dedented = t.line > base.line and t.column < base.column
    return dedented or t.value in CLOSE or t.value == ","


class RecursiveGroups:
    def __init__(self, projection: Projection, semantic: Semantic):
        self.n = projection
        self.t = projection.tokens
        self.sem = semantic
        # Nested, incomplete input can cause repeated visits to the same tail.
        self.remaining = 8 * len(self.t) + 96

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _source_end(self, base: int, separator: int) -> int | None:
        """Only a comma following the equation body can precede another helper."""
        i = separator
        pattern = tactic = False
        while i < len(self.t):
            self.remaining -= 1
            if self.remaining < 0:
                return None
            v = self.t[i].value
            if i > separator and _boundary(self.t[i], self.t[base]):
                break
            if v in {"|", "match", "match?"}:
                pattern = True
            elif v in {":=", "=>"}:
                pattern = False
                tactic = self._word(i + 1) == "by" and self._word(i + 2) != "{"
            elif (v == "," and not pattern) or (v == ";" and not tactic):
                break
            i = self.n.pairs.get(i, i) + 1
        return i

    def _member(self, base: int, first: int) -> Member | None:
        name = first
        if self._word(first) == "@" and first + 1 in self.n.pairs:
            name = self.n.pairs[first + 1] + 1
        if name >= len(self.t) or self.t[name].kind != "ident":
            return None
        # A canonical compiler range includes all patterns, attributes after
        # the name and termination clauses. The parsed comma is unambiguous.
        if evidence := self.sem.recursive_bindings.get(self.t[name].start):
            stop, proof = evidence
            end = bisect_left(self.t, stop, lo=name, key=lambda token: token.start)
            return Member(first, name, end, proof)
        header = _header(self.t, name + 1)
        if not header:
            return None
        colon, sep = header
        end = self._source_end(base, sep)
        if end is None or end <= sep + 1:
            return None
        rhs = sep + 1 if self.t[sep].value == ":=" else None
        if colon < sep:
            proof = self.n.scope_at(base).proposition(self.t[colon:sep], self.n.binders)
        else:
            proof = rhs is not None and proof_value(self.t[rhs : min(end, rhs + 32)])
        return Member(first, name, end, proof, sep)

    def _erase(self, start: int, group: list[Member]) -> None:
        # Keep the group's "let rec" when at least one member computes.
        # Remove one separator per erased member, regardless of its order.
        data = [m for m in group if not m.proof]
        if not data:
            end = group[-1].end
            self.n.hide(start, end + int(self._word(end) == ";"))
            return
        self.n.hide(group[0].first, data[0].first)
        for member in group:
            if member.proof and member.first > data[0].first:
                self.n.hide(member.first - 1, member.end)
            sep = member.separator
            if not member.proof and sep is not None and self.t[sep].value == ":=":
                self.n.argument(sep + 1, member.end, False)

    def _use(self, i: int) -> None:
        """A parenthesized proof application may itself take program expressions."""
        if self._word(i - 1) == "(" and (end := self.n.pairs.get(i - 1)) is not None:
            j = i + 1
            while j < end:
                if j not in self.n.pairs and self.t[j].kind not in {"ident", "literal", "number"}:
                    break
                j = self.n.pairs.get(j, j) + 1
            if j == end:
                self.n.hide(i - 1, end + 1)
                return
        self.n.hide(i, i + 1)

    def _binding_at(self, first: int, i: int) -> int | None:
        """A parameter or pattern can introduce a new local with this spelling."""
        for j in range(i - 1, max(first, i - 96) - 1, -1):
            v = self.t[j].value
            if v in {":=", "=>", ";", "return", "exact", "in", "with"}:
                break
            if v in BINDER_PREFIXES or v in {"|", "intro", "for"}:
                return j
        return None

    def _shadow_end(self, binder: int, i: int, end: int) -> int:
        """Keep a whole lambda body visible, including uses of the shadowing parameter."""
        if self.t[binder].value in LOCAL_BINDINGS and i == binder + 1:
            return end
        j = binder + 1
        while j < end:
            self.remaining -= 1
            if self.remaining < 0:
                return end
            if j > i and (_boundary(self.t[j], self.t[binder]) or self.t[j].value == ";"):
                break
            j = self.n.pairs.get(j, j) + 1
        return j

    def _uses_in(self, names: set[str], start: int, first: int, end: int) -> None:
        depth = 0
        shadowed: dict[str, int] = {}
        for j in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            t = self.t[j]
            if not depth and _out_of_scope(t, self.t[start]):
                return
            depth += int(j in self.n.pairs) - int(t.value in CLOSE)
            name = canonical(t.value)
            if name not in names or j < shadowed.get(name, 0):
                continue
            if (binder := self._binding_at(first, j)) is not None:
                shadowed[name] = self._shadow_end(binder, j, end)
            else:
                self._use(j)

    def _source_uses(self, start: int, group: list[Member]) -> None:
        names = {
            canonical(self.t[m.name].value) for m in group if m.proof and m.separator is not None
        }
        # Mutual recursion makes a proof available in earlier data bodies.
        for m in group:
            if not m.proof and m.separator is not None:
                self._uses_in(names, start, m.separator, m.end)
        i = group[-1].end
        first = i + int(self._word(i) == ";")
        self._uses_in(names, start, first, len(self.t))

    def _group(self, start: int) -> bool:
        group = []
        first = start + 2
        while block := self._member(start, first):
            group.append(block)
            if self._word(block.end) != ",":
                break
            first = block.end + 1
        if not group:
            return False
        self._erase(start, group)
        # A rejected declaration can have a compiler result but no term
        # information. Use lexical scope only for members lacking a typed range.
        if any(m.proof and m.separator is not None for m in group):
            self._source_uses(start, group)
        return True

    def project(self) -> set[int]:
        """Identify groups already handled before ordinary let bindings."""
        handled = set()
        for i, token in enumerate(self.t):
            if token.value == "rec" and i and self.t[i - 1].value == "let" and self._group(i - 1):
                handled.add(i - 1)
        return handled

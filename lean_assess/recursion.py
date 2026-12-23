"""Separate proof helpers from executable members of Lean local recursive groups."""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass

from .identifiers import canonical
from .lexer import CLOSE
from .model import Semantic, Token
from .prop_types import proof_value
from .records import Projection
from .resolution import DATA
from .syntax import BINDER_PREFIXES, LOCAL_BINDINGS, outer_indices
from .type_terms import codomain


@dataclass(frozen=True)
class Member:
    first: int
    name: int
    end: int
    proof: bool
    separator: int | None = None
    known_data: bool = False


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


def _layout_end(t: Token, base: Token, column: int) -> bool:
    if t.value in CLOSE:
        return True
    if base.value == t.value == "|" and (t.line == base.line or t.column <= base.column):
        return True
    if t.line <= base.line or t.column > column:
        return False
    return t.column < column or t.value not in {"|", "termination_by", "decreasing_by"}


def _out_of_scope(t: Token, indent: int, continuation: bool) -> bool:
    # A comma inside a member can still belong to an equation pattern.
    return t.value in CLOSE or (continuation and (t.value == "," or t.column < indent))


@dataclass
class _Body:
    """One member's outer terms. Balanced expressions are skipped as units."""

    first: Token
    column: int
    pattern: bool = False
    tactic: bool = False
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

    def ended(self, t: Token, previous: Token, following: str) -> bool:
        v = t.value
        if v in CLOSE or self.line_ends(t, previous):
            return True
        if v in {"|", "match", "match?"}:
            self.pattern = True
        elif v in {":=", "=>"}:
            self.pattern = False
        elif v in {"by", "do"}:
            self.tactic = following != "{"
        elif v in LOCAL_BINDINGS and not self.tactic:
            self.pending += 1
        elif v == ";" and not self.tactic:
            if not self.pending:
                return True
            self.pending -= 1
        return v == "," and not self.pattern


class RecursiveGroups:
    def __init__(self, projection: Projection, semantic: Semantic):
        self.n = projection
        self.t = projection.tokens
        self.sem = semantic
        # Nested, incomplete input can cause repeated visits to the same tail.
        self.remaining = 8 * len(self.t) + 96

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _indent(self, i: int) -> int:
        line = self.t[i].line
        first = bisect_left(self.t, line, hi=i, key=lambda t: t.line)
        return self.t[first].column

    def _body_start(self, separator: int) -> int:
        first = separator + int(self._word(separator) == ":=")
        if self._word(first) == "by" and first + 1 < len(self.t):
            first += 1
        return min(first, len(self.t) - 1)

    def _source_end(self, base: int, separator: int) -> int | None:
        """Only a comma following the equation body can precede another helper."""
        # An inline "let rec" can be farther right than the entire next
        # line. Respect the first term or pattern before testing indentation.
        first = self._body_start(separator)
        column = min(self.t[base].column, self.t[first].column)
        body = _Body(self.t[first], column)
        i = separator
        while i < len(self.t):
            self.remaining -= 1
            if self.remaining < 0:
                return None
            if body.ended(self.t[i], self.t[i - 1], self._word(i + 1)):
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
        proof, data = self._result(base, self.t[colon:sep], sep, end)
        return Member(first, name, end, proof, sep, data)

    def _result(self, base: int, typ: list[Token], sep: int, end: int) -> tuple[bool, bool]:
        """An unknown result is distinct from a recognized data type."""
        if not typ:
            rhs = sep + 1
            proof = self.t[sep].value == ":=" and proof_value(self.t[rhs : min(end, rhs + 32)])
            return proof, False
        proof = self.n.scope_at(base).proposition(typ, self.n.binders)
        tail = codomain(typ)
        return proof, bool(tail and tail[0] in DATA)

    def _data_bodies(self, member: Member) -> None:
        sep = member.separator
        if sep is None:
            return
        if self.t[sep].value == ":=":
            self.n.argument(sep + 1, member.end, False)
        if not member.known_data:
            return
        # A direct tactic on the right of a data equation computes its value.
        pattern = False
        for j in outer_indices(self.t, sep):
            if j >= member.end:
                break
            if self.t[j].value == "|":
                pattern = True
            elif pattern and self.t[j].value == "=>":
                self.n.argument(j + 1, member.end, False)
                pattern = False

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
            if not member.proof:
                self._data_bodies(member)

    def _use(self, i: int) -> None:
        """A parenthesized proof application may itself take program expressions."""
        # A named argument labels a slot in the callee. Its spelling has
        # no connection to a local proof with the same name.
        if self._word(i + 1) == ":=" and self._word(i - 1) in {"(", "{", ","}:
            return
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
        """A lambda owns indented lines and nested let continuations."""
        if self.t[binder].value in {"intro", "for"}:
            return end
        if self.t[binder].value in LOCAL_BINDINGS and i == binder + 1:
            return end
        column = self._indent(binder)
        nested = 0
        j = binder + 1
        while j < end:
            self.remaining -= 1
            if self.remaining < 0:
                return end
            if j > i and _layout_end(self.t[j], self.t[binder], column):
                break
            if self.t[j].value in LOCAL_BINDINGS:
                nested += 1
            elif self.t[j].value == ";":
                if not nested:
                    break
                nested -= 1
            j = self.n.pairs.get(j, j) + 1
        return j

    def _parameters(self, member: Member, end: int) -> set[str]:
        """Sibling proof names are shadowed by the data function's own binders."""
        parameters = set()
        j = member.name + 1
        while j < end and self.t[j].value != ":":
            if j in self.n.pairs:
                stop = min(end, self.n.pairs[j])
                for t in self.t[j + 1 : stop]:
                    if t.value in {":", ":="}:
                        break
                    parameters.add(canonical(t.value))
                j = stop + 1
            else:
                parameters.add(canonical(self.t[j].value))
                j += 1
        return parameters

    def _uses_in(self, names: set[str], first: int, end: int, indent: int = 0) -> None:
        if not names:
            return
        depth = 0
        shadowed: dict[str, int] = {}
        for j in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            t = self.t[j]
            if not depth and _out_of_scope(t, indent, indent > 0):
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
                visible = names.difference(self._parameters(m, m.separator))
                self._uses_in(visible, m.separator, m.end)
        i = group[-1].end
        first = i + int(self._word(i) == ";")
        # Stop at an enclosing group's closing token or a dedent out of
        # this continuation. An inline let can wrap to a lower column.
        indent = self._indent(start)
        if indent < self.t[start].column:
            indent += 1
        self._uses_in(names, first, len(self.t), indent)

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

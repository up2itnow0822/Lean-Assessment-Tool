"""Separate proof helpers from executable members of Lean local recursive groups."""

from __future__ import annotations

from bisect import bisect_left
from dataclasses import dataclass

from .arguments import lambda_value
from .identifiers import canonical
from .lexer import CLOSE
from .local_scopes import LocalScopes
from .model import Semantic, Token
from .prop_types import proof_value
from .records import Projection
from .recursive_layout import Scope
from .resolution import DATA
from .syntax import outer_indices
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


class RecursiveGroups(LocalScopes):
    def __init__(self, projection: Projection, semantic: Semantic):
        super().__init__(projection)
        self.sem = semantic
        self.commas: set[int] = set()
        self.parameters: dict[int, tuple[set[str], int]] = {}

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
        end = self.body_end(base, sep)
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
            lambda_value(self.n, sep + 1, member.known_data)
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

    def _nested_parameters(self, j: int, names: set[str], shadowed: dict[str, int]) -> None:
        """A nested helper can reuse a proof name as a data parameter."""
        if entry := self.parameters.get(j):
            params, stop = entry
            for key in params.intersection(names):
                shadowed[key] = max(stop, shadowed.get(key, 0))

    def _uses_in(self, names: set[str], first: int, end: int, scope: Scope | None = None) -> None:
        if not names:
            return
        depth = 0
        shadowed: dict[str, int] = {}
        for j in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            t = self.t[j]
            if not depth and scope and j not in self.commas and scope.ended(t, self._word(j - 1)):
                return
            self._nested_parameters(j, names, shadowed)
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
                visible = names.difference(self.parameters[m.name][0])
                self._uses_in(visible, m.separator, m.end)
        self._continuation(start, group[-1].end, names)

    def local_proof(self, start: int, separator: int, end: int) -> None:
        """A named nonrecursive proof is visible only after its own body."""
        if self.sem.version or start + 2 >= separator:
            return
        name = self.t[start + 1]
        if name.kind != "ident" or name.value in {"_", "rec", "mut"}:
            return
        head = self.t[start + 2 : separator]
        if not any(head[i].value == ":" for i in outer_indices(head)):
            return
        self._continuation(start, end, {canonical(name.value)})

    def _continuation(self, start: int, i: int, names: set[str]) -> None:
        first = i + int(self._word(i) == ";")
        # Stop at an enclosing group's closing token or a dedent out of
        # this continuation. An inline let can wrap to a lower column.
        indent = self._indent(start)
        if indent < self.t[start].column:
            indent += 1
        self._uses_in(names, first, len(self.t), Scope(indent, block=self._statement(start)))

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
        return self.t[start].line > self.t[start - 1].line or previous in {"then", "else", "=>"}

    def _group(self, start: int) -> list[Member]:
        group = []
        first = start + 2
        while block := self._member(start, first):
            group.append(block)
            if self._word(block.end) != ",":
                break
            first = block.end + 1
        return group

    def _index(self, group: list[Member]) -> None:
        # A later recursive group can still reference an earlier proof.
        # Record every group before resolving any uses across groups.
        self.commas.update(m.end for m in group[:-1])
        for m in group:
            if m.separator is not None and not m.proof:
                self.parameters[m.name] = (self._parameters(m, m.separator), m.end)

    def project(self) -> set[int]:
        """Identify groups already handled before ordinary let bindings."""
        groups = {}
        for i, token in enumerate(self.t):
            if token.value != "rec" or not i or self.t[i - 1].value != "let":
                continue
            if group := self._group(i - 1):
                groups[i - 1] = group
                self._index(group)
        for start, group in groups.items():
            self._erase(start, group)
            # A rejected declaration can lack typed ranges.
            if any(m.proof and m.separator is not None for m in group):
                self._source_uses(start, group)
        return set(groups)

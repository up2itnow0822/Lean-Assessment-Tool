"""Separate proof helpers from executable members of Lean local recursive groups."""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Collection
from dataclasses import dataclass
from itertools import pairwise

from .domain_names import parameter_ranges
from .identifiers import canonical
from .lambda_values import lambda_value
from .lexer import CLOSE
from .local_scopes import LocalScopes, Shadows
from .model import Semantic, Token
from .names import Record
from .pair_fields import Pair, result_pair
from .records import Projection
from .recursive_layout import Scope
from .resolution import DATA
from .syntax import FUN_ARROWS, outer_indices
from .type_terms import codomain


@dataclass(frozen=True)
class Member:
    first: int
    name: int
    end: int
    proof: bool
    separator: int | None = None
    known_data: bool = False


@dataclass(frozen=True)
class Helper:
    """A trailing declaration whose parameters belong only to its own body."""

    name: str
    first: int
    head: list[Token]
    typ: list[Token]
    separator: int
    end: int


def _header(tokens: list[Token], first: int) -> tuple[int, int] | None:
    """A colon inside a parameter group does not introduce the return type."""
    head = tokens[first : first + 97]
    colon = None
    for j in outer_indices(head):
        v = head[j].value
        if v in FUN_ARROWS or v in {";", "let", "have"}:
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
        self.groups: dict[int, list[Member]] = {}
        self.pair_bodies: dict[int, tuple[int, Pair]] = {}
        self.where: int | None = None
        self.commas: set[int] = set()
        self.parameters: dict[int, set[str]] = {}
        self.introduced: dict[int, dict[str, int]] = {}
        self.local_names: dict[int, set[str]] = {}

    @property
    def where_names(self) -> set[str]:
        """Names bound over the whole declaration by a trailing where group."""
        return self.local_names.get(self.where, set()) if self.where is not None else set()

    def _member(self, base: int, first: int, *, outline: bool = False) -> Member | None:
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
        if outline:
            return Member(first, name, end, False)
        typ = self.t[colon:sep]
        head = self.t[name + 1 : colon - int(bool(typ))]
        proof, data = self._result(base, head, typ, sep, end)
        if not proof and (shape := result_pair(typ, self.n.scope_at(base), self.n.binders)):
            self.pair_bodies[sep + int(self.t[sep].value == ":=")] = end, shape
        return Member(first, name, end, proof, sep, data)

    def _result(
        self, base: int, head: list[Token], typ: list[Token], sep: int, end: int
    ) -> tuple[bool, bool]:
        """An unknown result is distinct from a recognized data type."""
        if not typ:
            rhs = sep + 1
            proof = self.t[sep].value == ":=" and self.n.proof_term(rhs, end)
            return proof, False
        scope = self.n.scope_at(base)
        outer = self.n.visible_types(head + typ, base)
        proof = scope.proposition(typ, scope.helper_binders(head, outer))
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
                preceding = self._word(member.first - 1) in {",", ";"}
                self.n.hide(member.first - int(preceding), member.end)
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

    def index_parameters(self, name: int, separator: int, stop: int) -> None:
        """Index the local function's binders for queries from outer scopes."""
        names: set[str] = set()
        for i, visible in parameter_ranges(self.t, self.n.pairs, name + 1, separator):
            key = canonical(self.t[i].value)
            names.add(key)
            # Mark the label, then activate the parameter at the closing
            # delimiter. A scan starting at the body already has its own
            # typed parameters and must not shadow them a second time.
            self.introduced.setdefault(i, {})[key] = i + 1
            self.introduced.setdefault(visible - 1, {})[key] = stop
        self.parameters[name] = names

    def nested_parameters(self, j: int, names: Collection[str], shadowed: dict[str, int]) -> None:
        """A nested helper can reuse a proof name as a data parameter."""
        # Recursive names cover the group and its continuation. Resolve
        # that end only if an enclosing scope actually uses such a name.
        if j in self.groups and j != self.where and j not in self.introduced:
            bound = self.local_names[j]
            if any(key in names for key in bound):
                _, end = self.continuation(j, self.groups[j][-1].end, len(self.t))
                self.introduced[j] = dict.fromkeys(bound, end)
        for key, stop in self.introduced.get(j, {}).items():
            if key in names:
                shadowed[key] = max(stop, shadowed.get(key, 0))

    def _uses_in(self, names: set[str], first: int, end: int, scope: Scope | None = None) -> None:
        if not names:
            return
        depth = 0
        shadowed = Shadows()
        for j in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            t = self.t[j]
            if not depth and scope and j not in self.commas and scope.ended(t, self._word(j - 1)):
                return
            shadowed.advance(j)
            self.nested_parameters(j, names, shadowed.active)
            depth += int(j in self.n.pairs) - int(t.value in CLOSE)
            name = canonical(t.value)
            if name not in names or j < shadowed.active.get(name, 0):
                continue
            if (binder := self._binding_at(first, j)) is not None:
                shadowed.record(name, j, *self.shadow(binder, j, end))
            else:
                self._use(j)

    def _source_uses(self, start: int, group: list[Member]) -> None:
        names = {
            canonical(self.t[m.name].value) for m in group if m.proof and m.separator is not None
        }
        # Mutual recursion makes a proof available in earlier data bodies.
        for m in group:
            if not m.proof and m.separator is not None:
                visible = names.difference(self.parameters[m.name])
                self._uses_in(visible, m.separator, m.end)
        if start == self.where:
            self._uses_in(names, self.n.body, start)
        else:
            self._continuation(start, group[-1].end, names)

    def local_proof(self, start: int, separator: int, end: int, *, inferred: bool) -> None:
        """A named nonrecursive proof is visible only after its own body."""
        if self.sem.version or start + 2 > separator:
            return
        name = self.t[start + 1]
        if name.kind != "ident" or name.value in {"_", "rec", "mut"}:
            return
        head = self.t[start + 2 : separator]
        if not inferred and not any(head[i].value == ":" for i in outer_indices(head)):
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

    def _group(self, start: int) -> list[Member]:
        group = []
        first = start + 2
        while block := self._member(start, first):
            group.append(block)
            if self._word(block.end) != ",":
                break
            first = block.end + 1
        return group

    def _where_group(self, start: int, *, outline: bool = False) -> list[Member]:
        """Lean expands a trailing where into a recursive group before the body."""
        first = start + 1
        if first >= len(self.t):
            return []
        indent = self.t[first].column
        group = []
        while first < len(self.t) and self._word(first) != "finally":
            block = self._member(first, first, outline=outline)
            if block is None or block.end <= first:
                break
            group.append(block)
            first = block.end
            if self._word(first) == ";":
                first += 1
            elif first < len(self.t) and self.t[first].column != indent:
                break
        return group

    def _register(self, start: int, group: list[Member]) -> None:
        self.groups[start] = group
        self.local_names[start] = {canonical(self.t[m.name].value) for m in group}
        # A later recursive group can still reference an earlier proof.
        # Record every group before resolving any uses across groups.
        self.commas.update(m.end for m in group[:-1] if self._word(m.end) == ",")
        for m in group:
            if m.separator is not None and not m.proof:
                self.index_parameters(m.name, m.separator, m.end)

    def _collect(self) -> None:
        """Index all groups before resolving uses across different scopes."""
        for i, token in enumerate(self.t):
            if token.value != "rec" or not i or self.t[i - 1].value != "let":
                continue
            if group := self._group(i - 1):
                self._register(i - 1, group)
        if trailing := self._trailing():
            self.where, group = trailing
            self._register(self.where, group)

    def _trailing(self, *, outline: bool = False) -> tuple[int, list[Member]] | None:
        # "def x where" constructs a record. The helpers instead follow
        # a body or equations. A quoted where inside a group is local.
        for i in outer_indices(self.t, self.n.body):
            if self._word(i) == "where" and (group := self._where_group(i, outline=outline)):
                return i, group
        return None

    def leading_bindings(self) -> tuple[int, list[Helper]]:
        """A caller ends before its helpers but sees the whole group."""
        trailing = self._trailing(outline=True)
        if not trailing:
            return len(self.t), []
        start, group = trailing
        helpers = []
        for member in group:
            header = _header(self.t, member.name + 1)
            if not header:
                continue
            colon, sep = header
            typ = self.t[colon:sep]
            head = self.t[member.name + 1 : colon - int(bool(typ))]
            name = canonical(self._word(member.name))
            helpers.append(Helper(name, member.first, head, typ, sep, member.end))
        return start, helpers

    def _field_parameters(self, record: Record) -> None:
        """Use the same field scope for free names and argument classification.

        A label cannot hide a global in its own declaration. Its parameters
        end after its default, while the field is available in later fields.
        """
        if record.inherited:
            first = min(record.field_types)
            self.introduced.setdefault(first, {}).update(
                dict.fromkeys(record.inherited, len(self.t))
            )
        for start, end in record.field_types.items():
            key = canonical(self.t[start].value)
            stop = record.field_starts[key]
            self.index_parameters(start, end, stop)
            self.introduced.setdefault(start, {})[key] = start + 1
            self.introduced.setdefault(stop, {})[key] = len(self.t)

    def project(self, record: Record | None = None) -> set[int]:
        """Identify groups already handled before ordinary let bindings."""
        if record and record.field_types:
            self._field_parameters(record)
        if record and record.constructors:
            # Each constructor owns a separate telescope. A field name
            # becomes visible after its own type, until the next case.
            for name, stop in pairwise([*record.constructors, len(self.t)]):
                self.index_parameters(name, stop, stop)
        self._collect()
        for start, group in self.groups.items():
            self._erase(start, group)
            # A rejected declaration can lack typed ranges.
            if any(m.proof and m.separator is not None for m in group):
                self._source_uses(start, group)
        return set(self.groups)

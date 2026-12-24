"""Read proof arguments of explicit, directly called function parameters."""

from __future__ import annotations

from .applications import Applications, Signature
from .identifiers import canonical
from .lexer import CLOSE
from .local_scopes import ASSIGNMENTS, Shadows
from .model import Token
from .records import Projection
from .recursion import RecursiveGroups
from .resolution import DATA
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import ARROWS, codomain, matching_pairs, typed_binders


def domains(typ: list[Token]) -> list[list[Token]]:
    """Split a right-associative arrow spine, keeping each domain intact."""
    if len(typ) > 96 or any(t.value in {"∀", "forall", "⦃", "{", ":"} for t in typ):
        return []
    pairs = matching_pairs(typ)
    fields = []
    first, end = 0, len(typ)
    while first < end:
        if typ[first].value == "(" and pairs.get(first) == end - 1:
            first += 1
            end -= 1
            continue
        i = first
        while i < end and typ[i].value not in ARROWS:
            i = pairs.get(i, i) + 1
        if i == first or i + 1 == end:
            return []
        if i == end:
            break
        fields.append(typ[first:i])
        first = i + 1
    return fields


def explicit_domains(head: list[Token]) -> list[list[Token]]:
    """Only count positions whose order follows from the written signature."""
    if len(head) > 96 or any(t.value == ":=" for t in head):
        return []
    fields = []
    pairs = matching_pairs(head)
    i = 0
    while i < len(head):
        if head[i].value == ":":
            return fields + domains(head[i + 1 :])
        if head[i].value != "(" or i not in pairs:
            return []
        stop = pairs[i] + 1
        group = [typ for _, typ in typed_binders(head[i:stop])]
        if not group:
            return []
        fields.extend(group)
        i = stop
    return fields


class Callbacks(Applications):
    def __init__(self, projection: Projection, bindings: RecursiveGroups):
        super().__init__(projection)
        self.bindings = bindings

    def _role(self, domain: list[Token], at: int) -> bool | None:
        if self.n.scope_at(at).proposition(domain, self.n.binders):
            return True
        result = codomain(domain)
        return False if result and result[0] in DATA else None

    def _signature(self, typ: list[Token], at: int) -> Signature | None:
        """Only use ordinary arrows. Leave implicit and dependent calls to Lean."""
        args = domains(typ)
        if not args:
            return None
        fields = tuple(self._role(domain, at) for domain in args)
        proves = self.n.scope_at(at).proposition(typ, self.n.binders)
        if proves or any(role is not None for role in fields):
            return Signature(fields, proves)
        return None

    def _signatures(self, header: list[Token], at: int) -> dict[str, Signature]:
        callbacks = {}
        previous = None
        signature: Signature | None = None
        for name, typ in typed_binders(header):
            if typ is not previous:
                signature = self._signature(typ, at)
                previous = typ
            if signature and name != "_":
                callbacks[canonical(name)] = signature
            else:
                callbacks.pop(canonical(name), None)
        return callbacks

    def _calls(
        self, first: int, end: int, shapes: dict[str, Signature], blocked: set[str] | None = None
    ) -> None:
        if not shapes:
            return
        shadowed = Shadows()
        if blocked:
            shadowed.active.update(dict.fromkeys(blocked, end))
        names = shapes.keys()
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            shadowed.advance(i)
            self.bindings.nested_parameters(i, names, shadowed.active)
            name = canonical(self.t[i].value)
            if name not in shapes or i < shadowed.active.get(name, 0):
                continue
            if (binder := self._binding_at(first, i)) is not None:
                shadowed.record(name, i, *self.shadow(binder, i, end))
            elif self._head(first, i):
                self._apply(first, i, end, shapes[name])

    def _opens_block(self, i: int, nested: bool) -> bool:
        if self._word(i) == "{":
            return False
        previous = self._word(i - 1)
        return (
            previous == "do"
            or nested
            and previous in {"then", "else", "=>", "try", "finally", "repeat"}
        )

    def _statements(self, base: int) -> None:
        """Find aligned statements in do blocks, respecting nested delimiters."""
        blocks: list[tuple[int, int]] = []
        depth = 0
        for i in range(base, len(self.t)):
            t = self.t[i]
            depth -= int(t.value in CLOSE)
            newline = i > base and t.line > self.t[i - 1].line
            while blocks and (depth < blocks[-1][0] or newline and t.column < blocks[-1][1]):
                blocks.pop()
            if self._opens_block(i, bool(blocks)):
                blocks.append((depth, t.column))
                self.continuations.add(i)
            if blocks:
                self.do_indent[i] = blocks[-1][1]
                if newline and blocks[-1] == (depth, t.column):
                    self.continuations.add(i)
            depth += int(i in self.n.pairs)

    def _lambda(self, start: int) -> None:
        head = self.t[start + 1 : start + 97]
        j = next((k for k in outer_indices(head) if head[k].value in {"=>", "|", ";"}), None)
        if j is None or head[j].value != "=>":
            return
        arrow = start + j + 1
        if signatures := self._signatures(head[:j], start):
            end = self._shadow_end(start, arrow, len(self.t))
            self._calls(arrow + 1, end, signatures)

    def _recursive(self, start: int) -> None:
        """All members may introduce their own typed callback parameters."""
        group = self.bindings.groups[start]
        self.continuations.add(group[-1].end)
        helpers = {}
        for member in group:
            sep = member.separator
            if sep is None:
                continue
            helpers.update(self._named(member.name, sep))
            if not member.proof:
                shapes = self._signatures(self.t[member.name + 1 : sep], member.name)
                self._calls(sep, member.end, shapes)
        if helpers:
            for member in group:
                if member.separator is not None and not member.proof:
                    params = self.bindings.parameters[member.name][0]
                    self._calls(member.separator, member.end, helpers, params)
            if start == self.bindings.where:
                self._calls(self.n.body, start, helpers)
            else:
                self._following(start, group[-1].end, helpers)

    def _named(self, name: int, sep: int) -> dict[str, Signature]:
        """An annotated local function can also be called directly."""
        if name >= sep or self.t[name].kind != "ident" or self._word(name) in {"_", "mut", "rec"}:
            return {}
        head = self.t[name + 1 : sep]
        fields = explicit_domains(head)
        if not fields:
            return {}
        slots = tuple(self._role(typ, name) for typ in fields)
        start = next((i + 1 for i in outer_indices(head) if head[i].value == ":"), None)
        proves = start is not None and self.n.scope_at(name).proposition(
            head[start:], self.n.binders
        )
        if proves or any(role is not None for role in slots):
            return {canonical(self.t[name].value): Signature(slots, proves)}
        return {}

    def _following(self, start: int, stop: int, helpers: dict[str, Signature]) -> None:
        if helpers:
            first, end = self.continuation(start, stop, len(self.t))
            self._calls(first, end, helpers)

    def _separator(self, name: int) -> int | None:
        head = self.t[name : name + 96]
        for j in outer_indices(head):
            word = head[j].value
            if word in LOCAL_BINDINGS or word in {";", "=>", "where"}:
                break
            if word in ASSIGNMENTS or word == "|":
                return name + j
        return None

    def _fields(self, name: int) -> None:
        """A field declaration can take callbacks. Its name is not a call."""
        if name >= len(self.t):
            return
        indent = self.t[name].column
        while name < len(self.t) and self.t[name].column == indent and self.t[name].kind == "ident":
            sep = self._separator(name)
            if sep is None:
                return
            stop = self.body_end(name, sep)
            if stop is None or stop <= sep:
                return
            self.bindings.index_parameters(name, sep, stop)
            self._calls(sep, stop, self._signatures(self.t[name + 1 : sep], name))
            name = stop

    def _helper(self, start: int) -> None:
        if start in self.bindings.groups:
            self._recursive(start)
            return
        assign = self._separator(start + 1)
        if assign is not None and (end := self.body_end(start, assign)) is not None:
            self.continuations.add(end)
            self.initializers[start] = end
            self._calls(assign, end, self._signatures(self.t[start + 1 : assign], start))
            if self.t[assign].value in {":=", "|"}:
                self._following(start, end, self._named(start + 1, assign))

    def project(self) -> None:
        """Classify uses within an explicitly typed callback's own scope."""
        if not any(t.value in ARROWS or t.value in {"let", "have", "where"} for t in self.t):
            return
        base = self.n.body
        self._statements(base)
        # Record the start of a let's continuation before checking outer
        # parameters. A callback can be invoked there with no punctuation.
        for i in reversed(range(base, len(self.t))):
            if self.remaining <= 0:
                return
            if self.t[i].value in {"fun", "λ"}:
                self._lambda(i)
            elif self.t[i].value in LOCAL_BINDINGS:
                self._helper(i)
            elif i == self.bindings.where:
                self._recursive(i)
        if self._word(base - 1) == "where":
            self._fields(base)
        signatures = self._signatures(self.t[:base], base)
        if self.bindings.where is not None:
            for name in self.bindings.local_names[self.bindings.where]:
                signatures.pop(name, None)
        self._calls(base, len(self.t), signatures)

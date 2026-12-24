"""Read proof arguments of explicit, directly called function parameters."""

from __future__ import annotations

from .applications import Signature
from .direct_calls import DirectCalls
from .domain_names import Earlier
from .identifiers import canonical
from .local_scopes import ASSIGNMENTS, Shadows
from .model import Token
from .names import Declaration, Exports, Parameter
from .parameters import domains
from .prop_types import PropNames
from .statements import statements
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import ARROWS, matching_pairs, typed_binders


def explicit_domains(head: list[Token]) -> list[tuple[str, list[Token]]]:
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
        group = list(typed_binders(head[i:stop]))
        if not group:
            return []
        fields.extend(group)
        i = stop
    return fields


def callback_signature(typ: list[Token], props: PropNames, local: Exports) -> Signature | None:
    """Keep the argument roles visible when a callback was bound."""
    args = domains(typ)
    if not args:
        return None
    fields = tuple(Parameter(canonical(k), props.role(domain, local)) for k, domain in args)
    proves = props.proposition(typ, local)
    if proves or any(p.proof is not None for p in fields):
        return Signature(fields, proves)
    return None


class DefaultScope:
    """Accumulate the typed names preceding a default in declaration order."""

    def __init__(self, props: PropNames):
        self.props = props
        self.local: Exports = {}
        self.callbacks: dict[str, Signature] = {}

    def extend(self, earlier: list[Earlier]) -> None:
        for names, typ in earlier:
            if typ:
                self.props.infer_proposition(typ, self.local)
            decl = self.props.binding(typ, self.local) if typ else Declaration(False)
            signature = callback_signature(typ, self.props, self.local)
            for name in names:
                self.local[name] = decl
                if signature:
                    self.callbacks[name] = signature
                else:
                    self.callbacks.pop(name, None)


class Callbacks(DirectCalls):
    def _role(self, domain: list[Token], at: int) -> bool | None:
        return self.n.scope_at(at).role(domain, self.n.binders)

    def _signature(self, typ: list[Token], at: int) -> Signature | None:
        return callback_signature(typ, self.n.scope_at(at), self.n.binders)

    def _signatures(
        self, header: list[Token], at: int, *, bare: bool = False
    ) -> dict[str, Signature]:
        callbacks = {}
        previous = None
        signature: Signature | None = None
        for name, typ in typed_binders(header, bare=bare):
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
                self.apply_signature(first, i, end, shapes[name])

    def _statements(self, base: int) -> None:
        bindings = {}
        for i, block, start in statements(self.t, self.n.pairs, base):
            self.do_indent[i] = block.column
            if start:
                self.continuations.add(i)
                if self._word(i) in LOCAL_BINDINGS:
                    bindings[i] = block
                if self._word(i - 1) == "|":
                    self.fallbacks.add(i - 1)
        self.action_ends = {i: block.stop for i, block in bindings.items()}

    def _lambda(self, start: int) -> None:
        head = self.t[start + 1 : start + 97]
        j = next((k for k in outer_indices(head) if head[k].value in {"=>", "|", ";"}), None)
        if j is None or head[j].value != "=>":
            return
        arrow = start + j + 1
        signatures = self._signatures(head[:j], start, bare=True)
        methods = self.receivers(head[:j], start, bare=True)
        if signatures or methods:
            end = self._shadow_end(start, arrow, len(self.t))
            self._calls(arrow + 1, end, signatures)
            self.calls(arrow + 1, end, methods)

    def _member(self, name: int, sep: int, end: int) -> None:
        """A local helper may bind a callback or a method receiver."""
        header = self.t[name + 1 : sep]
        self._calls(sep, end, self._signatures(header, name))
        self.calls(sep, end, self.receivers(header, name))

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
                self._member(member.name, sep, member.end)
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
        slots = tuple(Parameter(canonical(k), self._role(typ, name)) for k, typ in fields)
        start = next((i + 1 for i in outer_indices(head) if head[i].value == ":"), None)
        proves = start is not None and self.n.scope_at(name).proposition(
            head[start:], self.n.binders
        )
        if proves or any(p.proof is not None for p in slots):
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
            self._member(name, sep, stop)
            name = stop

    def _helper(self, start: int) -> None:
        if start in self.bindings.groups:
            self._recursive(start)
            return
        assign = self._separator(start + 1)
        if assign is not None and (end := self.body_end(start, assign)) is not None:
            self.continuations.add(end)
            self.initializers[start] = end
            self._member(start + 1, assign, end)
            named = self._named(start + 1, assign) if self._word(assign) in {":=", "|"} else {}
            self.local(start, assign, named)

    def _local_scopes(self, base: int) -> None:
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
        if self._word(base - 1) == "where":
            self._fields(base)
        for i, inputs in self.ascribed.items():
            if self._head(base, i):
                self._direct(base, i, len(self.t), inputs)

    def project(self, inherited: dict[str, Signature] | None = None) -> None:
        """Classify uses within an explicitly typed callback's own scope."""
        selected = self.selected()
        if (
            not selected
            and not inherited
            and not self.ascribed
            and not self.methods
            and not any(
                t.value in ARROWS or t.value in {"let", "have", "where", "∀", "forall"}
                for t in self.t
            )
        ):
            return
        base = self.n.body
        self._local_scopes(base)
        signatures = self._signatures(self.t[:base], base)
        if self.bindings.where is not None:
            # Trailing helpers scope over the entire body, including
            # continuations introduced earlier in the source.
            self._recursive(self.bindings.where)
            for name in self.bindings.local_names[self.bindings.where]:
                signatures.pop(name, None)
        if inherited:
            self._calls(base, len(self.t), inherited, self.bindings.where_names)
        self._calls(base, len(self.t), signatures)
        self.calls(base, len(self.t), selected, local=True)

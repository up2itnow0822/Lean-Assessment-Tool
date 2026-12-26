"""Look up same-file methods on written receiver types and short application chains."""

from __future__ import annotations

from dataclasses import replace
from functools import cached_property
from itertools import islice

from .completed_calls import completed_calls
from .expected_dot import wrapped_member
from .identifiers import canonical, components, first_component, parent_name
from .mapped_wrappers import available
from .model import Program, Token
from .names import Declaration, Exports, member_owners
from .receivers import Receivers
from .result_terms import ResultTerms
from .selected_values import core_value, select
from .specialization import arity
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import CONTAINERS, typed_binders, ungroup
from .value_scope import literal_receiver

_SOME = {"some", "Option.some", "_root_.Option.some"}


def _prefixes(namespace: str) -> tuple[str, ...]:
    name = canonical(namespace.removesuffix("."))
    result = []
    while name:
        result.append(name + ".")
        name = parent_name(name)
    return (*result, "")


class MethodLinks(Receivers):
    """Use the same scoped binder lookup as operations. Never run project code."""

    def __init__(self, body: ResultTerms, program: Program):
        n = body.source
        super().__init__(n)
        self.body = body
        self.program = program
        self.table = n.props.names.internal
        self.ambiguous = n.props.names.ambiguous
        self.prefixes = _prefixes(n.props.namespace)
        self.results: dict[int, Declaration] = {}
        self.functions: dict[int, Declaration] = {}

    def _lookup(self, path: str) -> str:
        if path.startswith("_root_."):
            return path[7:] if path[7:] in self.table else ""
        for prefix in self.prefixes:
            if prefix + path in self.table:
                return prefix + path
        return ""

    def _member(self, owner: Declaration, part: str) -> str | None:
        typ = owner.receiver_type
        if not typ or first_component(typ) in self.n.binders:
            return ""
        for candidate in member_owners(lambda name, _: self.table.get(self._lookup(name)), typ):
            key = self._lookup(candidate + "." + part)
            if key in self.ambiguous or self._lookup(candidate) in self.ambiguous:
                return None
            if key:
                return key
        return ""

    def _collection_step(self, i: int, owner: Declaration, part: str) -> Declaration | None:
        """Cross a standard getter without inventing a local link for it."""
        if not owner.components:
            return None
        scope = self.n.scope_at(i)
        receiver = core_value(scope, owner)
        key = receiver.receiver_type
        if key.removeprefix("_root_.") not in CONTAINERS | {"Prod"} or not available(
            scope, {}, key + "." + part
        ):
            return None
        result = select(scope, {}, receiver, [part], [])
        if not result or result.arity and result.arity.required:
            return None
        return result if result.receiver_type else None

    def _complete(self, i: int, owner: Declaration, final: bool) -> bool:
        """After supplying only the receiver, a method may still be a function."""
        arity = owner.arity
        if not arity:
            return False
        if final and arity.required > 1:
            self.functions[i] = replace(owner, arity=arity.applied(1))
        return arity.accepts(1)

    def _target(self, i: int, owner: Declaration, path: str, *, receiver: str = "") -> None:
        names = ["_root_." + receiver] if receiver else []
        self.results.pop(i, None)
        self.functions.pop(i, None)
        parts = list(islice(components(path), 13))
        for index, part in enumerate(parts[:12], 1):
            key = self._member(owner, part)
            if key == "" and index < len(parts) and (step := self._collection_step(i, owner, part)):
                owner = step
                continue
            if not key:
                break
            names.append("_root_." + key)
            owner = self.table[key]
            if not self._complete(i, owner, index == len(parts)):
                break
        else:
            # A partial chain cannot supply a receiver to the next expression.
            if 0 < len(parts) <= 12:
                self.results[i] = owner
        if names:
            self.program.targets[self.t[i].start] = tuple(names)

    def _selected(self, i: int, name: str) -> str:
        """A unique selection still supplies a receiver for subsequent methods."""
        targets = self.program.targets.get(self.t[i].start)
        if targets is None:
            return name
        return targets[0] if len(targets) == 1 else ""

    @staticmethod
    def _constant(value: Declaration, has_field: bool) -> bool:
        """A method can be unknown even when its receiver is a unique local constant."""
        if not value.arity or not value.arity.accepts(0):
            return False
        if value.receiver_type:
            return True
        return has_field and not (value.predicate or value.witness or value.data_family)

    def _file_value(self, i: int, name: str) -> None:
        """A declared name wins over a projection. Keep the constant and its methods."""
        name = self._selected(i, name)
        if not name or self._word(i - 1) in {"`", "."}:
            return
        prefix = name
        for _ in range(13):
            if key := self._lookup(prefix):
                if key in self.ambiguous:
                    break
                value = self.table[key]
                if not self._constant(value, prefix != name):
                    break
                if prefix == name:
                    self.results[i] = value
                else:
                    self._target(i, value, name[len(prefix) + 1 :], receiver=key)
                break
            prefix = parent_name(prefix)
            if not prefix or prefix == "_root_":
                break

    def _leading(self, names: dict[int, str], typ: list[Token]) -> None:
        t = self.t
        starts = {self.body.first, *self.body.arms.values()}
        if typ and (wrapped := wrapped_member(self.body, typ)):
            start, expected_type = wrapped
            if start in names:
                self._target(start, expected_type, names[start])
        for i, name in names.items():
            if self._word(i - 1) != ".":
                continue
            if i - 1 in starts:
                expected = typ
            elif i >= 5 and t[i - 2].value == ":=" and t[i - 4].value == ":":
                expected = t[i - 3 : i - 2]
            else:
                continue
            if expected and expected[0].kind == "ident":
                self._target(i, self.n.scope_at(i).binding(expected, self.n.binders), name)

    def _grouped_signature(self, names: dict[int, str]) -> None:
        """Resolve grouped values and retain bare parameter names for ordinary lookup."""
        if any(self._word(i - 1) == "." for i in names):
            for _, i, label, receiver in self.grouped_receivers(self.n.parameters_start):
                if i not in names or i >= self.n.body or self._word(i - 1) != ".":
                    continue
                if receiver:
                    self._target(i, receiver, label)
                else:
                    names[i] = label

    def _signature_owner(
        self, i: int, path: str, ends: dict[str, int], shadows: set[int]
    ) -> Declaration | None:
        key = first_component(path)
        site = self.receiver_sites.get(i, self.t[i])
        if site.start in self.n.receiver_bindings or site.start in shadows:
            return self.n.receiver_bindings.get(site.start)
        if key in ends and ends[key] <= site.start:
            return self.n.binders.get(key)
        if site is self.t[i]:
            self._file_value(i, path)
        elif (target := self._lookup(key)) and target not in self.ambiguous:
            value = self.table[target]
            if value.arity and value.arity.accepts(0):
                return value
        return None

    def signature(self, names: dict[int, str], shadows: set[int]) -> None:
        """Resolve a nested receiver before a parameter or a visible same-file value."""
        ends = {canonical(k): t[-1].end for k, t in typed_binders(self.t[: self.n.body]) if t}
        self._grouped_signature(names)
        for i, path in names.items():
            if "." not in path:
                continue
            if owner := self._signature_owner(i, path, ends, shadows):
                self._target(i, owner, path[len(first_component(path)) + 1 :])

    def _function(self, binder: int, i: int) -> Declaration | None:
        """Read a local function with grouped parameters and a written result."""
        if i != binder + 1 or self._word(binder) not in LOCAL_BINDINGS:
            return None
        if signature := self._binding_signature(i):
            header, result, _ = signature
            if header and result:
                decl = self.n.scope_at(i).binding(result, self.n.binders, header)
                return replace(decl, arity=arity(header, result))
        return None

    @cached_property
    def _matched_item(self) -> Declaration | None:
        """Read the subject before a pattern binds its new names."""
        t = self.body.tokens
        if len(t) < 3 or t[0].value != "match":
            return None
        stop = next((i for i in outer_indices(t[:100], 1) if t[i].value == "with"), 0)
        subject = ungroup(t[1:stop])
        if len(subject) == 1:
            params = {canonical(k): typ for k, typ in typed_binders(self.t[: self.n.body])}
            return self._option_item(params.get(canonical(subject[0].value), []))
        if len(subject) < 2 or subject[0].value not in _SOME:
            return None
        name = subject[0].value
        scope = self.n.scope_at(self.body.first)
        if first_component(name) in self.n.binders or scope._visible(name):
            return None
        return literal_receiver(scope, subject[1:])

    def _payload(self, binder: int, i: int, input_type: list[Token]) -> Declaration | None:
        """A directly matched constructor can supply a field's written type."""
        if i + 1 not in self.body.arms or self._word(i + 1) != "=>":
            return None
        pattern = binder + 1 + int(self._word(binder + 1) == ".")
        if i != pattern + 1 or self._word(pattern) not in _SOME:
            return None
        if self._word(self.body.first) == "|":
            return self._option_item(input_type)
        return self._matched_item

    def _option_item(self, typ: list[Token]) -> Declaration | None:
        if not typ or len(typ) > 96:
            return None
        scope = self.n.scope_at(self.body.first)
        domain = ungroup(typ)
        if not domain or scope.nominal(domain[0].value) != "_root_.Option":
            return None
        item = ungroup(domain[1:])
        if len(item) != 1 or item[0].kind != "ident":
            return None
        return scope.binding(item, self.n.binders)

    def _type(self, binder: int, i: int, input_type: list[Token]) -> Declaration:
        """Follow a complete single-term initializer through one local alias."""
        if self._word(i + 1) == ":=" and (i + 2 in self.results or i + 2 in self.functions):
            end = i + 3
            if (
                end == len(self.t)
                or self._word(end) == ";"
                or (
                    self.t[end].line > self.t[end - 1].line
                    and self.t[end].column <= self.t[binder].column
                )
            ):
                if i + 2 in self.functions:
                    return self.functions[i + 2]
                return replace(self.results[i + 2], arity=None)
        if self._word(binder) == "|" and (item := self._payload(binder, i, input_type)):
            return item
        if function := self._function(binder, i):
            return function
        return super()._type(binder, i, input_type)

    def _wrapped_input(self, first: int) -> Declaration | None:
        """A grouped annotation can supply the result of a type-preserving wrapper."""
        if self._word(first) == "(" and first in self.n.pairs:
            end = self.n.pairs[first]
            return self._ascribed(first + 1, end) or literal_receiver(
                self.n.scope_at(first), self.t[first : end + 1]
            )
        return self.results.get(first)

    def _call_result(self, decl: Declaration, first: int, count: int) -> Declaration | None:
        if not decl.arity or not decl.arity.accepts(count):
            return None
        if count == 1 and decl.type_arguments and decl.type_arguments.same_input_type:
            return self._wrapped_input(first + 1) or decl
        return decl

    def _call(self, first: int, count: int, names: dict[int, str]) -> Declaration | None:
        """Only a complete application can supply the receiver to a later method."""
        if not count:
            return self.results.get(first)
        if first in self.functions:
            decl = self.functions[first]
        elif self.t[first].start in self.program.local_tokens:
            return None
        elif key := self._lookup(self._selected(first, names[first])):
            if key in self.ambiguous:
                return None
            decl = self.table[key]
        elif (
            count == 1
            and names[first] in {"id", "_root_.id"}
            and self.t[first].start not in self.program.targets
        ):
            return self._wrapped_input(first + 1)
        else:
            return None
        return self._call_result(decl, first, count)

    def _owner(self, key: str, context: Exports) -> Declaration | None:
        if key in context:
            return context[key]
        if bound := self.n.props.section_variable(key):
            return bound.declaration
        return None

    def _constant_method(self, i: int) -> None:
        """A grouped constant needs no binder. Link the call at its method token."""
        site = self.receiver_sites.get(i)
        if not site:
            return
        name = canonical(site.value)
        key = self._lookup(name)
        if key in self.ambiguous:
            return
        if key:
            owner = self.table[key]
            if not owner.arity or not owner.arity.accepts(0):
                return
        else:
            return
        self._target(i, owner, canonical(self._word(i)))

    def _resolve(self, uses: dict[int, str], typ: list[Token]) -> None:
        for i, path, context in self.contexts(uses, typ):
            key = first_component(path)
            if not (owner := self._owner(key, context)):
                self._constant_method(i)
                continue
            if owner.arity and not owner.arity.accepts(0):
                if key == path:
                    self.functions[i] = owner
            elif key == path:
                self.results[i] = owner
            else:
                self._target(i, owner, path[len(key) + 1 :])

    def _receivers(self, names: dict[int, str], local: set[int], heads: set[int]) -> dict[int, str]:
        """Collect scoped uses and attach results whose file-level owner is explicit."""
        uses = {}
        for i, name in names.items():
            if (
                i not in heads
                and "." not in name
                and self._word(i - 1) not in {"(", ":=", "id", "_root_.id"}
            ):
                continue
            if i in local:
                uses[i] = name
            else:
                self._file_value(i, name)
        for _, i, name, receiver in self.grouped_receivers(self.n.body):
            if i not in names:
                continue
            if receiver:
                self._target(i, receiver, name)
            else:
                uses[i] = name
        return uses

    def record(self, names: dict[int, str], local: set[int], typ: list[Token]) -> None:
        """Keep the method as a target even when its receiver is a local variable."""
        calls = completed_calls(self.n, names)
        uses = self._receivers(names, local, {first for first, _ in calls.values()})
        self._leading(names, typ)
        if uses:
            self._resolve(uses, typ)
            if any(self._word(i - 1) == ":=" for i in self.results.keys() | self.functions.keys()):
                self._resolve(uses, typ)
        for i, (first, count) in calls.items():
            if owner := self._call(first, count, names):
                self._target(i, owner, names[i])

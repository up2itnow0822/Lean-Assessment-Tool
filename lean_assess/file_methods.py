"""Look up same-file methods on written receiver types and short application chains."""

from __future__ import annotations

from dataclasses import replace
from functools import cached_property
from itertools import islice

from .completed_calls import completed_calls
from .expected_dot import wrapped_member
from .identifiers import canonical, components, first_component, parent_name
from .model import Program, Token
from .names import Declaration, Exports, member_owners
from .receivers import Receivers
from .result_terms import ResultTerms
from .specialization import arity
from .syntax import LOCAL_BINDINGS
from .type_terms import typed_binders, ungroup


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

    def _member(self, owner: Declaration, part: str) -> str:
        typ = owner.receiver_type
        if not typ or first_component(typ) in self.n.binders:
            return ""
        for candidate in member_owners(lambda name, _: self.table.get(self._lookup(name)), typ):
            key = self._lookup(candidate + "." + part)
            if key in self.ambiguous or self._lookup(candidate) in self.ambiguous:
                return ""
            if key:
                return key
        return ""

    def _target(self, i: int, owner: Declaration, path: str, *, receiver: str = "") -> None:
        names = ["_root_." + receiver] if receiver else []
        self.results.pop(i, None)
        self.functions.pop(i, None)
        parts = list(islice(components(path), 13))
        for index, part in enumerate(parts[:12], 1):
            key = self._member(owner, part)
            if not key:
                break
            names.append("_root_." + key)
            owner = self.table[key]
            if not owner.arity or not owner.arity.accepts(1):
                if index == len(parts) and owner.arity and owner.arity.required > 1:
                    self.functions[i] = replace(owner, arity=owner.arity.applied(1))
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
                if not value.receiver_type or not value.arity or not value.arity.accepts(0):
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

    def signature(self, names: dict[int, str]) -> None:
        """Only an earlier parameter can supply the type of a signature receiver."""
        ends = {canonical(k): t[-1].end for k, t in typed_binders(self.t[: self.n.body]) if t}
        self._grouped_signature(names)
        for i, path in names.items():
            if "." not in path:
                continue
            key = first_component(path)
            owner = self.n.binders.get(key)
            if owner and key in ends and ends[key] <= self.t[i].start:
                self._target(i, owner, path[len(key) + 1 :])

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
    def _matched_parameter(self) -> list[Token]:
        """Take the type only from a direct match on a named parameter."""
        t = self.body.tokens
        if len(t) < 3 or t[0].value != "match" or t[2].value != "with":
            return []
        subject = canonical(t[1].value)
        parameters = {canonical(k): t for k, t in typed_binders(self.t[: self.n.body])}
        return parameters.get(subject, [])

    def _payload(self, binder: int, i: int, input_type: list[Token]) -> Declaration | None:
        """A directly matched constructor can supply a field's written type."""
        if i + 1 not in self.body.arms or self._word(i + 1) != "=>":
            return None
        pattern = binder + 1 + int(self._word(binder + 1) == ".")
        if i != pattern + 1 or self._word(pattern) not in {
            "some",
            "Option.some",
            "_root_.Option.some",
        }:
            return None
        typ = input_type if self._word(self.body.first) == "|" else self._matched_parameter
        return self._option_item(typ)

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
            return self.results.get(first + 1)
        else:
            return None
        return decl if decl.arity and decl.arity.accepts(count) else None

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

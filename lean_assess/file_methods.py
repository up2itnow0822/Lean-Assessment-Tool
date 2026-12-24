"""Look up same-file methods on written receiver types and short application chains."""

from __future__ import annotations

from dataclasses import replace
from functools import cached_property
from itertools import islice

from .completed_calls import completed_calls
from .identifiers import canonical, components, first_component, parent_name
from .model import Program, Token
from .names import Declaration, Exports
from .receivers import Receivers
from .records import Projection
from .specialization import arity
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import typed_binders, ungroup


def _arms(tokens: list[Token], start: int) -> set[int]:
    """Recognize only direct alternatives. A nested branch needs its own expected type."""
    head = tokens[start].value
    if head not in {"if", "bif", "match", "|"}:
        return set()
    markers = {"then", "else"} if head in {"if", "bif"} else {"=>"}
    starts = set()
    for i in outer_indices(tokens, start + 1):
        word = tokens[i].value
        if word in {"if", "bif", "match", "let", "have", "fun", "λ", "do", "where"}:
            return set()
        if word in markers:
            starts.add(i + 1)
    return starts


def _prefixes(namespace: str) -> tuple[str, ...]:
    name = canonical(namespace.removesuffix("."))
    result = []
    while name:
        result.append(name + ".")
        name = parent_name(name)
    return (*result, "")


class MethodLinks(Receivers):
    """Use the same scoped binder lookup as operations. Never run project code."""

    def __init__(self, n: Projection, program: Program):
        super().__init__(n)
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
        key = self._lookup(typ + "." + part)
        if key in self.ambiguous or typ.removeprefix("_root_.") in self.ambiguous:
            return ""
        return key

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

    def _file_value(self, i: int, name: str) -> None:
        """A declared name wins over a projection. Keep the constant and its methods."""
        if self.t[i].start in self.program.targets or self._word(i - 1) in {"`", "."}:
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

    @cached_property
    def _alternatives(self) -> set[int]:
        return _arms(self.t, self.n.body)

    def _leading(self, names: dict[int, str], typ: list[Token]) -> None:
        t = self.t
        starts = self._alternatives | {self.n.body}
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

    def signature(self, names: dict[int, str]) -> None:
        """Only an earlier parameter can supply the type of a signature receiver."""
        ends = {canonical(k): t[-1].end for k, t in typed_binders(self.t[: self.n.body]) if t}
        for i, path in names.items():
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
        start = self.n.body
        if self._word(start) != "match" or self._word(start + 2) != "with":
            return []
        subject = canonical(self._word(start + 1))
        parameters = {canonical(k): t for k, t in typed_binders(self.t[:start])}
        return parameters.get(subject, [])

    def _payload(self, binder: int, i: int, input_type: list[Token]) -> Declaration | None:
        """In a direct Option arm the some binder has the written element type."""
        if i + 2 not in self._alternatives or self._word(i + 1) != "=>":
            return None
        pattern = binder + 1 + int(self._word(binder + 1) == ".")
        if i != pattern + 1 or self._word(pattern) not in {
            "some",
            "Option.some",
            "_root_.Option.some",
        }:
            return None
        typ = input_type if self._word(self.n.body) == "|" else self._matched_parameter
        if not typ or len(typ) > 96:
            return None
        scope = self.n.scope_at(self.n.body)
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
        elif key := self._lookup(names[first]):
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
        if key in self.n.props.variables:
            return self.n.props.variables[key][-1].declaration
        return None

    def _resolve(self, uses: dict[int, str], typ: list[Token]) -> None:
        for i, path, context in self.contexts(uses, typ):
            key = first_component(path)
            if not (owner := self._owner(key, context)):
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

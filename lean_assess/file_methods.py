"""Look up same-file methods on written receiver types and short application chains."""

from __future__ import annotations

from dataclasses import replace
from itertools import islice

from .identifiers import canonical, components, first_component, parent_name
from .model import Program, Token
from .names import Declaration, Exports
from .receivers import Receivers
from .records import Projection
from .specialization import arity
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import typed_binders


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

    def _target(self, i: int, owner: Declaration, path: str, *, receiver: str = "") -> None:
        names = ["_root_." + receiver] if receiver else []
        self.results.pop(i, None)
        parts = list(islice(components(path), 13))
        for part in parts[:12]:
            if not owner.receiver_type or first_component(owner.receiver_type) in self.n.binders:
                break
            key = self._lookup(owner.receiver_type + "." + part)
            if (
                not key
                or key in self.ambiguous
                or owner.receiver_type.removeprefix("_root_.") in self.ambiguous
            ):
                break
            names.append("_root_." + key)
            owner = self.table[key]
            if not owner.arity or not owner.arity.accepts(1):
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

    def _leading(self, names: dict[int, str], typ: list[Token]) -> None:
        t = self.t
        starts = _arms(t, self.n.body) | {self.n.body}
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
        j = i + 1
        while j in self.n.pairs and j - i < 96:
            j = self.n.pairs[j] + 1
        if j == i + 1 or j - i > 96 or self._word(j) != ":":
            return None
        if result := self._annotation(j - 1):
            header = self.t[i + 1 : j]
            decl = self.n.scope_at(i).binding(result, self.n.binders, header)
            return replace(decl, arity=arity(header, result))
        return None

    def _type(self, binder: int, i: int, input_type: list[Token]) -> Declaration:
        """Follow a complete single-term initializer through one local alias."""
        if self._word(i + 1) == ":=" and i + 2 in self.results:
            end = i + 3
            if (
                end == len(self.t)
                or self._word(end) == ";"
                or (
                    self.t[end].line > self.t[end - 1].line
                    and self.t[end].column <= self.t[binder].column
                )
            ):
                return replace(self.results[i + 2], arity=None)
        if function := self._function(binder, i):
            return function
        return super()._type(binder, i, input_type)

    def _group(self, first: int, end: int, names: dict[int, str]) -> Declaration | None:
        """Propagate the result of one complete method or an unshadowed unary call."""
        if first + 1 == end:
            return self.results.get(first)
        if first + 2 != end or first not in names:
            return None
        if first + 1 not in names and self.t[first + 1].kind not in {"number", "literal"}:
            return None
        if self.t[first].start in self.program.local_tokens:
            return self.functions.get(first)
        if key := self._lookup(names[first]):
            if key in self.ambiguous:
                return None
            decl = self.table[key]
            if decl.arity and decl.arity.accepts(1):
                return decl
        elif (
            names[first] in {"id", "_root_.id"} and self.t[first].start not in self.program.targets
        ):
            return self.results.get(first + 1)
        return None

    def _groups(self, names: dict[int, str]) -> None:
        for first, close in self.n.pairs.items():
            i = close + 2
            if i not in names or self._word(close + 1) != "." or self._word(first) != "(":
                continue
            if owner := self._group(first + 1, close, names):
                self._target(i, owner, names[i])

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
                if owner.arity.accepts(1) and key == path:
                    self.functions[i] = owner
            elif key == path:
                self.results[i] = owner
            else:
                self._target(i, owner, path[len(key) + 1 :])

    def _receivers(self, names: dict[int, str], local: set[int]) -> dict[int, str]:
        """Collect scoped uses and attach results whose file-level owner is explicit."""
        uses = {
            i: names[i]
            for i in local
            if first_component(names[i]) != names[i]
            or self._word(i - 1) in {"(", ":=", "id", "_root_.id"}
        }
        for i, name in names.items():
            if i not in local and (
                "." in name or self._word(i - 1) in {"(", ":=", "id", "_root_.id"}
            ):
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
        uses = self._receivers(names, local)
        self._leading(names, typ)
        if uses:
            self._resolve(uses, typ)
            if any(self._word(i - 1) == ":=" for i in self.results):
                self._resolve(uses, typ)
        self._groups(names)

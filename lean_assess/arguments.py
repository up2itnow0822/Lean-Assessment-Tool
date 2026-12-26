"""Recognize common proof and value arguments when elaboration is unavailable."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING

from .atoms import atom_end, vector_suffix
from .call_groups import Supplied
from .delayed import Boundary
from .identifiers import canonical
from .input_roles import input_shape
from .lambda_values import group_start
from .lexer import CLOSE
from .local_scopes import LocalScopes
from .local_terms import binding_separator
from .model import Token
from .names import Parameter, Shape
from .record_origins import Initializers
from .record_values import (
    assignments,
    body_type,
    inferred_operands,
    project_elements,
    resolve_path,
    resolve_type,
    update_start,
)
from .records import Projection, entries
from .scoped import operand_start
from .sequence_literals import prefix
from .syntax import FUN_ARROWS, outer_indices
from .type_terms import (
    ARROWS,
    codomain,
    group_indices,
    matching_pairs,
    result_forms,
    ungroup,
)
from .value_scope import literal_type

if TYPE_CHECKING:
    from .recursion import RecursiveGroups
    from .result_bodies import ResultBodies

BRANCH = FUN_ARROWS | {"then", "else", "exact", "refine", "refine'", "return"}


def _shape_name(typ: list[Token], tail: list[str]) -> tuple[str, str]:
    if tail in (["if"], ["match"]):
        shapes = {_simple_shape(t, result) for t, result in result_forms(typ)}
        return shapes.pop() if len(shapes) == 1 else ("", "")
    return _simple_shape(typ, tail)


def _payload_type(typ: list[Token], wrapper: str) -> str:
    """Keep a grouped product or function distinct from its first component."""
    pairs = matching_pairs(typ)
    candidates = [i for i in pairs if i and typ[i - 1].value == wrapper and typ[i].value == "("]
    if len(candidates) != 1:
        return ""
    first = candidates[0]
    nested = ungroup(typ[first : pairs[first] + 1])
    if not nested or any(nested[i].value in ARROWS | {"×", "⊕"} for i in outer_indices(nested)):
        return ""
    return nested[0].value


def _simple_shape(typ: list[Token], tail: list[str]) -> tuple[str, str]:
    if not tail or "×" in tail or "⊕" in tail:
        return "", ""
    if tail[0] == "{" and any(t.value in {"∕", "/"} for t in typ):
        return "Subtype", ""
    if tail[0] not in {"Option", "IO"} or len(tail) != 2:
        return tail[0], ""
    name = _payload_type(typ, tail[0]) if tail[1] == "(" else tail[1]
    return name, tail[0]


@dataclass(frozen=True, slots=True)
class Result:
    """A result type only describes its own body and direct alternatives."""

    end: int
    shape: Shape | None = None
    wrapper: str = ""


class ResultScopes(LocalScopes):
    def __init__(self, projection: Projection):
        super().__init__(projection)
        self.inner: dict[int, Result] = {}
        self.record_origins = Initializers(projection)
        self.previous: dict[int, int] = {}

    def result(self, typ: list[Token], tail: list[str], end: int) -> Result:
        name, wrapper = _shape_name(typ, tail)
        shape = self.n.props.shape(name) if name else None
        if (
            wrapper == "Option"
            or name.removeprefix("_root_.")
            in {"List", "Option", "Array", "Vector", "Subtype", "Prod", "PProd"}
            or "×" in tail
        ):
            # A function result is already past the arrow. Keep that
            # distinction from an argument which is itself a callback.
            forms = list(result_forms(typ))
            domain = forms[0][0] if len(forms) == 1 else typ
            layout = input_shape(self.n.props, domain, self.n.binders)
            if layout and (not wrapper or layout.sequence):
                return Result(end, layout)
        return Result(end, shape, wrapper)

    def local(self, start: int, assign: int | None, end: int | None = None) -> None:
        if assign is None or self._word(assign) != ":=":
            return
        stop = end if end is not None else self.body_end(start, assign)
        if not stop or stop <= assign + 1:
            return
        if self._word(start) in {"let", "have"}:
            # Nested assignments can share an end. The next tactic follows
            # the outermost complete binding, including a possible separator.
            after = stop + int(self._word(stop) == ";")
            self.previous.setdefault(after, start)
            self.record_origins.add(start + 1, assign, stop)
        header = self.t[start + 1 : assign]
        k = next((i + 1 for i in outer_indices(header) if header[i].value == ":"), len(header))
        typ = header[k:]
        self.inner[assign + 1] = self.result(typ, codomain(typ), stop)

    def index(self, bindings: RecursiveGroups) -> None:
        for members in bindings.groups.values():
            for member in members:
                self.local(member.name, member.separator, member.end)
        for i in range(self.n.body, len(self.t)):
            word = self.t[i].value
            if word in {"let", "have"} and i not in bindings.groups:
                self.local(i, binding_separator(self.t, i))
            elif word in {"finally", "refine", "refine'"}:
                self.subgoals(i)
        for start, stop, original in assignments(self):
            if (result := self.inner.get(original)) and result.shape:
                self.inner[start] = replace(result, end=stop)

    def subgoals(self, start: int) -> None:
        """An exact term for a field need not have the type of the whole record."""
        first = self.t[start]
        step = first.value != "finally"
        i = start + 1
        if i >= len(self.t):
            return
        indent = first.column if step else self.t[i].column
        boundary = Boundary(split=False)
        while i < len(self.t):
            self.remaining -= 1
            if self.remaining < 0:
                return
            t = self.t[i]
            if boundary.ends(t, self._word(i - 1)) or (t.line > first.line and t.column < indent):
                break
            i = self.n.pairs.get(i, i) + 1
        # The initial argument of refine still belongs to the enclosing goal.
        begin = start + 1 + int(step)
        if begin < i:
            self.inner[begin] = Result(i)


class Arguments:
    def __init__(
        self, nested: Projection, term_end: Callable[[list[Token], int], int], paths: ResultBodies
    ):
        self.n = nested
        self.t = nested.tokens
        self.pairs = nested.pairs
        self.scopes = ResultScopes(nested)
        self.end = term_end
        self.paths = paths
        self.pair_results = False

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _limit(self, i: int) -> int:
        """Exclusive end of a single application argument."""
        if i >= len(self.t) or self.t[i].value in CLOSE.keys() | {",", ";", "then", "else", "|"}:
            return i
        if self.t[i].value == "by":
            return self.end(self.t, i)
        return atom_end(self.n, i, len(self.t))

    def _fields(self, shape: Shape) -> tuple[Parameter, ...]:
        """Resolve the original field types only when a constructor is supplied."""
        types = shape.field_types or ("",) * len(shape.fields)
        return tuple(
            Parameter(key, proof, shape=resolve_type(self.n, owner))
            for (key, proof), owner in zip(shape.fields, types, strict=True)
        )

    def _apply(self, i: int, shape: Shape, explicit: bool) -> None:
        inputs = tuple(Parameter(k, None, implicit=True) for k in shape.implicits)
        inputs += self._fields(shape)
        supplied = Supplied()
        for _ in inputs:
            if (end := self._limit(i)) <= i:
                break
            if self._word(i) == "(" and self._word(i + 2) == ":=":
                name = canonical(self._word(i + 1))
                if name in supplied.named or self.pairs.get(i) != end - 1:
                    return
                supplied.named[name] = (i + 3, end - 1)
            else:
                supplied.ordinary.append((i, end))
            i = end
        supplied.bind(inputs, explicit, self.n)

    def supplied(self, targets: list[tuple[int, int, Shape]]) -> None:
        """Project complete operands after calls have assigned their parameter types.

        Projecting a record can introduce targets for its fields. Processing
        them on this worklist bounds nesting without recursive calls.
        """
        seen = set()
        for first, end, shape in targets:
            if first >= end or (first, end) in seen:
                continue
            seen.add((first, end))
            for i, j in self.paths.direct(first, end, stop_at_lambda=bool(shape.callback)):
                if self._word(i) == "by":
                    self.n.argument(i, j, False)
                if i > first and self._word(i - 1) == "return" and shape.sequence:
                    # Peel the monad once. A payload can itself be a container.
                    self.n.argument(i, j, False, resolve_type(self.n, shape.sequence[1]))
                    continue
                self.scopes.record_origins.follow(i, j, shape)
                project_elements(self.n, i, j, shape)
                self.scopes.record_origins.products.applied(i, j, shape)
                if self._word(i) in {"⟨", "{"} and self.pairs.get(i) != j - 1:
                    continue
                if self._word(i) in {"⟨", "{", "."}:
                    self._literal(i, shape, direct=True)

    def list_arguments(self, data: set[int]) -> None:
        # A preceding operand can look like an indexing receiver. Once a call
        # has been bound, a separate list argument is unambiguous.
        for i in tuple(data):
            if self._word(i) == "[" and not operand_start(self.t, i):
                self._items(i, supplied=True)

    def _tuple(self, i: int, shape: Shape) -> None:
        if i not in self.pairs:
            return
        end = self.pairs[i]
        if not shape.constructor:
            return
        starts = [i + 1]
        for j in outer_indices(self.t, i + 1):
            if j >= end:
                break
            if self.t[j].value == ",":
                starts.append(j + 1)
        if len(starts) != len(shape.fields):
            return
        for a, b, slot in zip(
            starts, [z - 1 for z in starts[1:]] + [end], self._fields(shape), strict=True
        ):
            self._slot(a, b, slot)

    def _slot(self, a: int, b: int, slot: Parameter) -> None:
        # A field can have an unresolved projection type or sort. In that
        # case the surrounding record alone cannot determine its role.
        if slot.proof is not None:
            self.n.argument(a, b, slot.proof, slot.shape)

    def _initializer(self, first: int, end: int) -> int | None:
        """A method can bind parameters before the assignment."""
        for i in outer_indices(self.t, first):
            if i >= end:
                return None
            if self._word(i) == ":=":
                return i + 1
        return None

    def _record(self, first: int, end: int, shape: Shape) -> None:
        shape = shape.named or shape
        fields = {slot.name: slot for slot in self._fields(shape)}
        positions = {}
        separator = ";" if self._word(first - 1) == "where" else ","
        if separator == ",":
            first = update_start(self.t, first, end)
        for a, b in entries(
            self.t, first, end, separator, fields, partial=shape.constructor is None
        ):
            key = canonical(self._word(a))
            slot = resolve_path(fields, key, self._fields)
            if slot and (start := self._initializer(a + 1, b)):
                positions[key] = (start, b)
                self._assignment(a, start, b, slot)
        if shape.constructor:
            self.n.reorder([positions[key] for key in fields if key in positions])

    def _assignment(self, label: int, start: int, end: int, slot: Parameter) -> None:
        """In `{ dispatch i := value }` the field's first argument is already bound."""
        if slot.shape and slot.shape.callback and start > label + 2:
            applied = body_type(self.n, slot.shape, self.t[label + 1 : start - 1])
            self.n.argument(start, end, False, applied)
        else:
            self._slot(start, end, slot)

    def _items(self, i: int, *, supplied: bool = False) -> None:
        """An entire element of a standard List, Array or Vector has sort Type."""
        end = self.pairs.get(i)
        if end is None or end <= i + 1:
            return
        marker = prefix(self.t, i)
        # An index or the lemma list of a tactic can have a different role.
        if not marker and not supplied and not operand_start(self.t, i):
            return
        if not literal_type(self.n.scope_at(i), marker):
            return
        first = i + 1
        for j in group_indices(self.t, self.pairs, first, end) + [end]:
            if j == end or self._word(j) == ",":
                self._element(first, j)
                first = j + 1

    def _element(self, first: int, end: int) -> None:
        # In `[(by ..) ▸ n]` it is only the complete transport that supplies
        # data. Pass through parentheses only if they enclose the whole item.
        while self._word(first) == "(" and self.pairs.get(first) == end - 1:
            first += 1
            end -= 1
        if first < end and self._word(first) in {"by", "sorry", "admit"}:
            self.n.argument(first, end, False)

    def _known(self, i: int, name: str) -> None:
        if name == "[":
            self._items(i)
        elif name == "'" and self._word(i - 1) == "]":
            self.n.argument(i + 1, self._limit(i + 1), True)
        elif vector_suffix(self.t, i, len(self.t)):
            if name == "#":
                # A width can be a complete group before the next argument.
                # Use its known end without rescanning a chain of suffixes.
                self.n.argument(i + 1, self.pairs.get(i + 1, i + 1) + 1, False)
                return
            scope = self.n.scope_at(i)
            if scope.namespace.startswith("BitVec.") or "BitVec." in scope.opened.scopes():
                self.n.argument(i + 1, self._limit(i + 1), True)
        elif "." in name and self.t[i].kind == "ident":
            owner, _, member = name.rpartition(".")
            shape = self.n.scope_at(i).shape(owner)
            if shape and shape.constructor == canonical(member):
                self._apply(i + 1, shape, self._word(i - 1) == "@")

    def _payload(self, i: int, wrapper: str) -> int | None:
        """A return supplies a value to IO or Option. Only Option accepts some."""
        if self._word(i - 1) != "return":
            if wrapper != "Option":
                return None
            if self._word(i) == ".":
                i += 1
            if self._word(i) not in {"some", "Option.some"}:
                return None
            i += 1
        self.n.argument(i, self._limit(i), False)
        return i

    def _converted(self, i: int) -> bool:
        return i in self.pairs and self._word(self.pairs[i] + 1) in {"|>", ".", "<|"}

    def _expected(
        self,
        i: int,
        shape: Shape | None,
        wrapper: str,
        *,
        direct: bool = True,
    ) -> None:
        if self._converted(i):
            return
        if wrapper:
            payload = self._payload(i, wrapper)
            if payload is None:
                return
            i = payload
        if shape:
            self._literal(group_start(self.t, i), shape, direct=direct)

    def _literal(self, i: int, shape: Shape, *, direct: bool) -> None:
        """The enclosing call can establish a shape even before a conversion."""
        if self._word(i) == "?":
            self.n.argument(i, self._limit(i), False)
        elif self._word(i) == "⟨" and direct:
            self._tuple(i, shape)
        elif self._word(i) == "{" and i in self.pairs:
            self._record(i + 1, self.pairs[i], shape)
        elif self._word(i) == "." and canonical(self._word(i + 1)) == shape.constructor:
            self._apply(i + 2, shape, False)

    def _begin(self, i: int, active: Result) -> None:
        if active.shape and not active.wrapper:
            # A trailing where, finally or termination clause is outside
            # the value, even though its tactics may close fields of that value.
            end = self.paths.expression_end(i, active.end)
            self.n.argument(i, end, False, active.shape)
        elif not active.wrapper and self.scopes.record_origins.relevant(i, active.end):
            for a, b in self.paths.direct(i, self.paths.expression_end(i, active.end)):
                inferred_operands(self.n, a, b, self.scopes.record_origins)
        self._expected(i, active.shape, active.wrapper)

    def _results(self, root: Result) -> Iterator[tuple[int, Result | None, Result | None, Result]]:
        """The innermost active result and any direct path through outer branches."""
        stack = [root]
        direct: dict[int, Result] = {}
        if root.shape:
            if self._word(self.n.body - 1) == "where":
                self._record(self.n.body, len(self.t), root.shape)
            direct.update((k, root) for k, _ in self.paths.direct(self.n.body, root.end))
        for i in range(len(self.t)):
            while i >= stack[-1].end:
                stack.pop()
            inner = self.scopes.inner.get(i)
            if inner:
                stack.append(Result(min(inner.end, stack[-1].end), inner.shape, inner.wrapper))
                if inner.shape:
                    direct.update((k, inner) for k, _ in self.paths.direct(i, stack[-1].end))
            # A let in an earlier arm can have an uncertain stop. The
            # direct return path of the next arm has its own type.
            yield i, inner, direct.get(i), stack[-1]

    def classify(self, root: Result, result_start: int) -> None:
        manual = root if self.pair_results else None
        for i, inner, returned, local in self._results(root):
            self._known(i, self.t[i].value)
            active = returned or local
            if i in (self.n.body, result_start) or inner:
                self._begin(i, active)
            elif i > self.n.body and self._word(i - 1) in BRANCH:
                if active.shape and not returned and self._word(i - 1) != "return":
                    continue
                # Direct pair results are projected along their actual
                # return paths. A branch or exact inside a call can have
                # a different type, even without parentheses.
                direct = active is not manual
                self._expected(i, active.shape, active.wrapper, direct=direct)

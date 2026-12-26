"""Recognize common proof and value arguments when elaboration is unavailable."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from .atoms import atom_end, vector_suffix
from .call_groups import Supplied
from .delayed import Boundary
from .identifiers import canonical
from .lexer import CLOSE
from .local_scopes import LocalScopes
from .model import Token
from .names import Parameter, Shape
from .records import Projection, entries
from .resolution import DATA
from .scoped import operand_start
from .sequence_literals import prefix
from .syntax import FUN_ARROWS, outer_indices
from .type_terms import (
    ARROWS,
    codomain,
    group_indices,
    lambda_arrow,
    matching_pairs,
    result_forms,
    typed_binders,
    ungroup,
)
from .value_scope import literal_type

BRANCH = FUN_ARROWS | {"then", "else", "exact", "refine", "refine'", "return"}


def _ungroup(t: list[Token], i: int) -> int:
    while i < len(t) and t[i].value == "(":
        i += 1
    return i


def _exact_data(binders: list[Token], tactic: list[Token]) -> bool:
    """Recognize an exact application of a data callback bound by the lambda."""
    i = 0
    while i < len(tactic) and tactic[i].value in {"skip", ";", "{"}:
        i += 1
    if i == len(tactic) or tactic[i].value != "exact":
        return False
    i = _ungroup(tactic, i + 1)
    if i == len(tactic):
        return False
    expected = canonical(tactic[i].value)
    for name, typ in reversed(list(typed_binders(binders))):
        if canonical(name) == expected:
            result = codomain(typ)
            return bool(result and result[0] in DATA)
    return False


def lambda_value(n: Projection, first: int, data_result: bool) -> None:
    """Mark the direct tactic body, leaving nested proof goals untouched."""
    t = n.tokens
    first = _ungroup(t, first)
    while first < len(t) and t[first].value in {"fun", "λ"}:
        head = t[first + 1 : first + 97]
        arrow = lambda_arrow(head)
        if arrow is None:
            return
        first = _ungroup(t, first + arrow + 2)
        if first < len(t) and t[first].value == "by":
            if data_result or _exact_data(head[:arrow], t[first + 1 : first + 33]):
                n.argument(first, len(t), False)
            return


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
        self.previous: dict[int, int] = {}

    def result(self, typ: list[Token], tail: list[str], end: int) -> Result:
        name, wrapper = _shape_name(typ, tail)
        shape = self.n.props.shape(name) if name else None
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
        header = self.t[start + 1 : assign]
        k = next((i + 1 for i in outer_indices(header) if header[i].value == ":"), len(header))
        typ = header[k:]
        self.inner[assign + 1] = self.result(typ, codomain(typ), stop)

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
    def __init__(self, nested: Projection, term_end: Callable[[list[Token], int], int]):
        self.n = nested
        self.t = nested.tokens
        self.pairs = nested.pairs
        self.scopes = ResultScopes(nested)
        self.end = term_end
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
            Parameter(key, proof, shape=self.n.props.shape(owner) if owner else None)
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

    def supplied(self, first: int, end: int, shape: Shape) -> None:
        """A complete anonymous constructor inherits its parameter's field roles."""
        if end - first > 256:
            return
        while self._word(first) == "(" and self.pairs.get(first) == end - 1:
            first += 1
            end -= 1
        if self._word(first) in {"⟨", "{"} and self.pairs.get(first) == end - 1:
            self._expected(first, shape, "")

    def _tuple(self, i: int, shape: Shape) -> None:
        if i not in self.pairs:
            return
        end = self.pairs[i]
        if self._converted(i) or not shape.constructor:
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
        if self._word(first + 1) == "with":
            first += 2
        for a, b in entries(
            self.t, first, end, separator, fields, partial=shape.constructor is None
        ):
            key = canonical(self._word(a))
            if key in fields and (start := self._initializer(a + 1, b)):
                slot = fields[key]
                positions[key] = (start, b)
                self._slot(start, b, slot)
        if shape.constructor:
            self.n.reorder([positions[key] for key in fields if key in positions])

    def _items(self, i: int) -> None:
        """An entire element of a standard List, Array or Vector has sort Type."""
        end = self.pairs.get(i)
        if end is None or end <= i + 1:
            return
        marker = prefix(self.t, i)
        # An index or the lemma list of a tactic can have a different role.
        if not marker and not operand_start(self.t, i):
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
                # Data positions need only the leading token. Never rescan
                # the remaining chain of suffixes at each numeric width.
                self.n.argument(i + 1, len(self.t), False)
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

    def _expected(self, i: int, shape: Shape | None, wrapper: str, *, direct: bool = True) -> None:
        if self._converted(i):
            return
        if wrapper:
            payload = self._payload(i, wrapper)
            if payload is None:
                return
            i = payload
        if not shape:
            return
        i = _ungroup(self.t, i)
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
            self.n.argument(i, active.end, False)
        self._expected(i, active.shape, active.wrapper)

    def classify(self, root: Result, result_start: int) -> None:
        if root.shape and self._word(self.n.body - 1) == "where":
            self._record(self.n.body, len(self.t), root.shape)
        manual = root if self.pair_results else None
        stack = [root]
        for i, t in enumerate(self.t):
            self._known(i, t.value)
            while i >= stack[-1].end:
                stack.pop()
            if inner := self.scopes.inner.get(i):
                stack.append(Result(min(inner.end, stack[-1].end), inner.shape, inner.wrapper))
            active = stack[-1]
            if i in (self.n.body, result_start) or inner:
                self._begin(i, active)
            elif i > self.n.body and self._word(i - 1) in BRANCH:
                # Direct pair results are projected along their actual
                # return paths. A branch or exact inside a call can have
                # a different type, even without parentheses.
                direct = active is not manual
                self._expected(i, active.shape, active.wrapper, direct=direct)

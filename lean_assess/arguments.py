"""Recognize common proof and value arguments when elaboration is unavailable."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from .applications import Supplied
from .atoms import atom_end, vector_suffix
from .delayed import Boundary
from .identifiers import KEYWORDS, canonical
from .lexer import CLOSE
from .local_scopes import LocalScopes
from .model import Token
from .names import Parameter, Shape
from .records import Projection, entries
from .resolution import DATA
from .syntax import FUN_ARROWS, outer_indices
from .type_terms import (
    ARROWS,
    codomain,
    lambda_arrow,
    matching_pairs,
    result_forms,
    typed_binders,
    ungroup,
)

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
        self.argument_end = 0

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _limit(self, i: int) -> int:
        """Exclusive end of a single application argument."""
        if i >= len(self.t) or self.t[i].value in CLOSE.keys() | {",", ";", "then", "else", "|"}:
            return i
        if self.t[i].value == "by":
            return self.end(self.t, i)
        return atom_end(self.n, i, len(self.t))

    def _apply(self, i: int, shape: Shape, explicit: bool) -> None:
        inputs = tuple(Parameter(k, None, implicit=True) for k in shape.implicits)
        inputs += tuple(Parameter(k, role) for k, role in shape.fields)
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

    def _tuple(self, i: int, shape: Shape) -> None:
        if i not in self.pairs:
            return
        end = self.pairs[i]
        if self._converted(i):
            return
        starts = [i + 1]
        for j in outer_indices(self.t, i + 1):
            if j >= end:
                break
            if self.t[j].value == ",":
                starts.append(j + 1)
        if len(starts) != len(shape.fields):
            return
        for a, b, (_, proof) in zip(
            starts, [z - 1 for z in starts[1:]] + [end], shape.fields, strict=True
        ):
            self.n.argument(a, b, proof)

    def _record(self, first: int, end: int, shape: Shape) -> None:
        fields = dict(shape.fields)
        positions = {}
        separator = ";" if self._word(first - 1) == "where" else ","
        if self._word(first + 1) == "with":
            first += 2
        for a, b in entries(self.t, first, end, separator, fields):
            key = canonical(self._word(a))
            if key not in fields:
                continue
            # A method can bind parameters before the assignment.
            for i in outer_indices(self.t, a + 1):
                if i >= b:
                    break
                if self._word(i) == ":=":
                    positions[key] = (i + 1, b)
                    self.n.argument(i + 1, b, fields[key])
                    break
        self.n.reorder([positions[key] for key in fields if key in positions])

    def _known(self, i: int, name: str) -> None:
        if name == "'" and self._word(i - 1) == "]":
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

    def _application(self, i: int) -> None:
        """Do not give a method argument the return type of the whole declaration."""
        if i < self.argument_end or self._word(i) != "(" or i <= self.n.body:
            return
        previous = self.t[i - 1]
        if previous.kind == "ident" and previous.value not in KEYWORDS:
            self.argument_end = self.pairs.get(i, i)

    def _branch(self, i: int, active: Result, root: Result) -> None:
        # ResultBodies visited the actual returned pairs. A conditional
        # inside an argument can have an unrelated type.
        inferred = self.pair_results and active is root
        direct = not inferred or (
            i >= self.argument_end and self._word(i - 1) not in {"then", "else"}
        )
        self._expected(i, active.shape, active.wrapper, direct=direct)

    def classify(self, root: Result, result_start: int) -> None:
        if root.shape and self._word(self.n.body - 1) == "where":
            self._record(self.n.body, len(self.t), root.shape)
        stack = [root]
        for i, t in enumerate(self.t):
            self._application(i)
            self._known(i, t.value)
            while i >= stack[-1].end:
                stack.pop()
            if inner := self.scopes.inner.get(i):
                stack.append(Result(min(inner.end, stack[-1].end), inner.shape, inner.wrapper))
            active = stack[-1]
            if i in (self.n.body, result_start) or inner:
                if active.shape and not active.wrapper:
                    self.n.argument(i, active.end, False)
                self._expected(i, active.shape, active.wrapper)
            elif i > self.n.body and self._word(i - 1) in BRANCH:
                self._branch(i, active, root)

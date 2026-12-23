"""Recognize common proof and value arguments when elaboration is unavailable."""

from __future__ import annotations

from collections.abc import Callable

from .identifiers import canonical
from .lexer import CLOSE
from .model import Token
from .names import Shape
from .records import Projection, entries
from .resolution import DATA
from .syntax import outer_indices
from .type_terms import codomain, result_forms, typed_binders

CHECKED = {"Option": {"get"}, "List": {"head", "getLast"}, "Array": {"back"}}
RECEIVER = {"Option": "o", "List": "as", "Array": "xs"}
FUNCTIONS = {
    f"{key}.{method}": Shape(((RECEIVER[key], False), ("h", True)), 1)
    for key, methods in CHECKED.items()
    for method in methods
}
BRANCH = {"=>", "then", "else", "exact", "refine", "return"}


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
    if first >= len(t) or t[first].value not in {"fun", "λ"}:
        return
    head = t[first + 1 : first + 97]
    arrow = next((j for j in outer_indices(head) if head[j].value in {"=>", "|", ";"}), None)
    if arrow is None or head[arrow].value != "=>":
        return
    i = _ungroup(t, first + arrow + 2)
    if i == len(t) or t[i].value != "by":
        return
    if data_result or _exact_data(head[:arrow], t[i + 1 : i + 33]):
        n.argument(i, len(t), False)


def _shape_name(typ: list[Token], tail: list[str]) -> tuple[str, bool]:
    if tail in (["if"], ["match"]):
        shapes = {_simple_shape(t, result) for t, result in result_forms(typ)}
        return shapes.pop() if len(shapes) == 1 else ("", False)
    return _simple_shape(typ, tail)


def _simple_shape(typ: list[Token], tail: list[str]) -> tuple[str, bool]:
    if not tail:
        return "", False
    if tail[0] == "{" and any(t.value in {"∕", "/"} for t in typ):
        return "Subtype", False
    if tail[0] != "Option":
        return tail[0], False
    i = next((j for j, t in enumerate(typ) if t.value == "Option"), len(typ)) + 1
    while i < len(typ) and typ[i].value == "(":
        i += 1
    return (typ[i].value if i < len(typ) else ""), True


class Arguments:
    def __init__(self, nested: Projection, term_end: Callable[[list[Token], int], int]):
        self.n = nested
        self.t = nested.tokens
        self.pairs = nested.pairs
        self.end = term_end
        self.receivers = {
            name: typ[0].value
            for name, typ in typed_binders(self.t[: nested.body])
            if typ and typ[0].value in CHECKED
        }

    def _word(self, i: int) -> str:
        return self.t[i].value if 0 <= i < len(self.t) else ""

    def _limit(self, i: int) -> int:
        """Exclusive end of a single application argument."""
        if i >= len(self.t) or self.t[i].value in CLOSE.keys() | {",", ";", "then", "else", "|"}:
            return i
        if self.t[i].value == "by":
            return self.end(self.t, i)
        return self.pairs.get(i, i) + 1

    def _apply(self, i: int, shape: Shape, explicit: bool) -> None:
        fields = dict(shape.fields)
        skip = shape.implicits if explicit else 0
        for _ in range(len(fields) + skip + 12):
            if not fields or (end := self._limit(i)) <= i:
                break
            if self._word(i) == "(" and self._word(i + 2) == ":=":
                name = self._word(i + 1)
                if name in fields:
                    self.n.argument(i + 3, end - 1, fields.pop(name))
            elif skip:
                skip -= 1
            else:
                key = next(iter(fields))
                self.n.argument(i, end, fields.pop(key))
            i = end

    def _tuple(self, i: int, shape: Shape) -> None:
        if i not in self.pairs:
            return
        end = self.pairs[i]
        starts = [i + 1]
        for j in outer_indices(self.t, i + 1):
            if j >= end:
                break
            if self.t[j].value == ",":
                starts.append(j + 1)
        if len(starts) != len(shape.fields):
            return
        holes = set()
        for a, b, (_, proof) in zip(
            starts, [z - 1 for z in starts[1:]] + [end], shape.fields, strict=True
        ):
            self.n.argument(a, b, proof)
            if self._word(i - 1) == "refine" and any(
                t.value in {"?_", "_", "?", "·"} for t in self.t[a:b]
            ):
                holes.add(proof)
        if holes == {True}:
            self.n.hide(end + 1, len(self.t))

    def _record(self, first: int, end: int, shape: Shape) -> None:
        fields = dict(shape.fields)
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
                    self.n.argument(i + 1, b, fields[key])
                    break

    def _getter(self, i: int, name: str) -> None:
        receiver, _, field = name.rpartition(".")
        if name in FUNCTIONS:
            self._apply(i + 1, FUNCTIONS[name], self._word(i - 1) == "@")
        elif field in CHECKED.get(self.receivers.get(receiver, ""), ()):
            self._apply(i + 1, Shape((("h", True),)), False)

    def _known(self, i: int, name: str) -> None:
        if name == "'" and self._word(i - 1) == "]":
            self.n.argument(i + 1, self._limit(i + 1), True)
        elif name in {"let", "have"}:
            self.receivers.pop(self._word(i + 1), None)
        elif "." in name and self.t[i].kind == "ident":
            owner, _, member = name.rpartition(".")
            shape = self.n.scope_at(i).shape(owner)
            if shape and shape.constructor == canonical(member):
                self._apply(i + 1, shape, self._word(i - 1) == "@")
            else:
                self._getter(i, name)

    def _payload(self, i: int) -> int | None:
        """An option is built by some or by returning a value in a do block."""
        if self._word(i - 1) != "return":
            if self._word(i) == ".":
                i += 1
            if self._word(i) not in {"some", "Option.some"}:
                return None
            i += 1
        self.n.argument(i, self._limit(i), False)
        return i

    def _expected(self, i: int, shape: Shape | None, optional: bool) -> None:
        if optional:
            payload = self._payload(i)
            if payload is None:
                return
            i = payload
        if not shape:
            return
        while self._word(i) == "(":
            i += 1
        if self._word(i) == "⟨":
            self._tuple(i, shape)
        elif self._word(i) == "{" and i in self.pairs:
            self._record(i + 1, self.pairs[i], shape)
        elif self._word(i) == "." and canonical(self._word(i + 1)) == shape.constructor:
            self._apply(i + 2, shape, False)

    def classify(self, typ: list[Token], tail: list[str]) -> None:
        name, optional = _shape_name(typ, tail)
        shape = self.n.props.shape(name) if name else None
        if shape and self._word(self.n.body - 1) == "where":
            self._record(self.n.body, len(self.t), shape)
        for i, t in enumerate(self.t):
            self._known(i, t.value)
            if i == self.n.body or i > self.n.body and self._word(i - 1) in BRANCH:
                self._expected(i, shape, optional)

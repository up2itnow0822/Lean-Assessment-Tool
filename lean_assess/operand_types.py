"""Transfer a known result layout through the type parameters shared by a call."""

from __future__ import annotations

import json
from functools import cache
from pathlib import Path
from typing import NamedTuple

from .application_terms import Call
from .identifiers import canonical
from .model import Token
from .names import Declaration, FieldType, Shape
from .type_arguments import partition_arguments
from .value_scope import DATA_TYPES


class Pattern(NamedTuple):
    owner: str
    args: tuple[Pattern | int | None, ...]


Template = Pattern | int | None


def _pattern(row) -> Template:
    if row is None or isinstance(row, int):
        return row
    return Pattern(row[0], tuple(_pattern(r) for r in row[1:]))


class Slot(NamedTuple):
    name: str
    implicit: bool
    default: bool
    typ: Template


class Signature(NamedTuple):
    result: Template
    slots: tuple[Slot, ...]


@cache
def layouts() -> dict[str, Signature]:
    table = Path(__file__).with_name("init-layouts.txt")
    rows = map(json.loads, table.read_text(encoding="utf-8").splitlines())
    return {
        name: Signature(_pattern(result), tuple(Slot(k, i, d, _pattern(t)) for k, i, d, t in slots))
        for name, result, slots in rows
    }


def component_role(value: Declaration) -> bool | None:
    """The type of a value alone need not tell us whether it is evidence."""
    if value.witness:
        return True
    if value.data_result or value.receiver_type.removeprefix("_root_.") in DATA_TYPES:
        return False
    return None


def pair_layout(pair: Declaration, left: FieldType, right: FieldType) -> Shape | None:
    """A PProd may carry a proof on either side. A Prod always holds two values."""
    if pair.receiver_type.removeprefix("_root_.") == "Prod":
        return Shape.pair(left, right) if left or right else None
    a, b = map(component_role, pair.components)
    if a is None and b is None and not (left or right):
        return None
    return Shape(
        (("fst", a), ("snd", b)),
        ("α", "β"),
        field_types=(left, right),
        polymorphic_product=True,
    )


def _children(owner: str, layout: Shape) -> tuple[FieldType, ...]:
    if layout.product and owner == "Prod":
        return layout.field_types
    if layout.callback and owner == "fun":
        return (layout.callback,)
    if layout.sequence and layout.sequence[0] == owner:
        return (layout.sequence[1],)
    return ()


def bind(template: Template, layout: FieldType, known: dict[int, FieldType]) -> None:
    """Only a matching type constructor exposes its parameters."""
    if isinstance(template, int) and layout:
        known.setdefault(template, layout)
    elif isinstance(template, Pattern) and isinstance(layout, Shape):
        parts = _children(template.owner, layout)
        for child, field in zip(template.args, parts, strict=False):
            bind(child, field, known)


def substitute(template: Template, known: dict[int, FieldType]) -> FieldType:
    if template is None:
        return ""
    if isinstance(template, int):
        return known.get(template, "")
    values = tuple(substitute(t, known) for t in template.args)
    if not any(values):
        return ""
    if template.owner == "Prod":
        return Shape.pair(*values)
    if template.owner == "fun":
        return Shape((), constructor=None, callback=values[0])
    return Shape((), constructor=None, sequence=(template.owner, values[0]))


class Operand(NamedTuple):
    term: list[Token]
    typ: Template
    position: int
    implicit: bool


def _receiver(signature: Signature, owner: str) -> int:
    """Lean uses the first explicit parameter headed by the receiver type."""
    for i, slot in enumerate(signature.slots):
        if not slot.implicit and isinstance(slot.typ, Pattern) and slot.typ.owner == owner:
            return i
    return -1


class Application(NamedTuple):
    values: list[Operand]
    missing: list[int]
    rest: list[list[Token]]

    def receiver_element(self, owner: str) -> list[Token]:
        """Read a written input type from the receiver's formal type variables."""
        target = next(
            (
                a.typ
                for a in self.values
                if not a.implicit and isinstance(a.typ, Pattern) and a.typ.owner == owner
            ),
            None,
        )
        if isinstance(target, Pattern) and len(target.args) == 1:
            return next(
                (a.term for a in self.values if a.implicit and a.position == target.args[0]), []
            )
        return []

    def result_type(self, signature: Signature) -> list[Token]:
        """The written type of a returned element, even when two aliases reduce alike."""
        target = signature.result
        if isinstance(target, Pattern) and len(target.args) == 1:
            target = target.args[0]
        return next((arg.term for arg in self.values if arg.position == target), [])


def match_layout(
    signature: Signature, call: Call, receiver: list[Token] | None
) -> Application | None:
    """Reserve named positions before filling the others, including implicit inputs under @."""
    offset = -1
    if receiver is not None:
        offset = _receiver(signature, call.name.rpartition(".")[0])
        if offset < 0:
            return None
    named, args = partition_arguments(call.args)
    found = []
    missing = []
    for i, slot in enumerate(signature.slots):
        if i == offset:
            found.append(Operand(receiver or [], slot.typ, i, False))
            continue
        value = named.pop(slot.name, None)
        if value is None and (call.explicit or not slot.implicit):
            value = next(args, None)
            if not value and not slot.default:
                missing.append(i)
        if value:
            found.append(Operand(value, slot.typ, i, slot.implicit))
    return Application(found, missing, _tail(call.args, named, list(args)))


def _tail(
    original: list[list[Token]], named: dict[str, list[Token]], positional: list[list[Token]]
) -> list[list[Token]]:
    """Keep surplus arguments in their written order, including any labels."""
    if not named:
        return positional
    tail = {id(arg) for arg in positional}
    return [
        arg
        for arg in original
        if id(arg) in tail
        or (
            len(arg) > 4
            and arg[0].value == "("
            and arg[2].value == ":="
            and canonical(arg[1].value) in named
        )
    ]


def operands(signature: Signature, call: Call, receiver: list[Token] | None) -> list[Operand]:
    """Match a whole application. Neither a partial call nor a surplus argument suffices."""
    match = match_layout(signature, call, receiver)
    return match.values if match and not match.rest and not match.missing else []

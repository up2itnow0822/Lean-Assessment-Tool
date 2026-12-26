"""Track a function passed to a callback as one element of a collection."""

from __future__ import annotations

from .application_terms import placeholder
from .identifiers import canonical
from .input_roles import lambda_binders
from .library import LIBRARY
from .mapped_aliases import explicit_alias
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .prop_types import PropNames
from .signature_containers import Receiver
from .specialization import lambda_parts

_CALLS = ("map", "filter", "filterMap", "flatMap", "bind", "foldl", "foldr", "all", "any")
COLLECTION_METHODS = frozenset(_CALLS) | {
    "head",
    "get",
    "getLast",
    "back",
    "headD",
    "getLastD",
    "getD",
}


def _collection_slots() -> dict[int, tuple[int, Parameter]]:
    # Compare the original formal parameter, including after dot notation
    # supplies the receiver. A project is free to define its own "foldl".
    table = {}
    for owner in ("List", "Array", "Option", "Vector"):
        for method in _CALLS:
            decl = LIBRARY.declarations.get(owner + "." + method)
            if decl and decl.inputs:
                callback = next(p for p in decl.inputs if not p.implicit and not p.receiver)
                # foldl consumes the accumulator before the element.
                label = "β" if (owner, method) == ("List", "foldl") else "α"
                element = next(p for p in decl.inputs if p.implicit and p.name == label)
                table[id(callback)] = int(method == "foldl"), element
    return table


_CALLBACKS = _collection_slots()


def accepts_element(slots: Parameters) -> bool:
    return any(id(slot) in _CALLBACKS for slot in slots)


def _parameter(term: list[Token], position: int) -> Token | None:
    while parts := lambda_parts(term):
        head, term = parts
        fields = lambda_binders(head)
        if not fields:
            break
        if position >= len(fields):
            position -= len(fields)
            continue
        name, typ = fields[position]
        if typ or name == "_":
            break
        return _site(head, fields, name, position)
    return None


def _site(
    head: list[Token], fields: list[tuple[str, list[Token]]], name: str, position: int
) -> Token | None:
    # The last binder shadows earlier binders with the same name. Count
    # bare occurrences only if no annotation also mentions this name.
    matches = [j for j, (label, _) in enumerate(fields) if label == name]
    sites = [t for t in head if t.kind == "ident" and canonical(t.value) == name]
    if matches[-1] == position and len(sites) == len(matches):
        return sites[-1]
    return None


def element_parameter(
    scope: PropNames,
    local: Exports,
    matched: list[tuple[Parameter, list[Token]]],
    receiver: Receiver,
) -> tuple[Token, Declaration] | None:
    """Find the binding site, so a later shadow with the same name stays independent."""
    for slot, arg in matched:
        if slot.receiver:
            receiver = Receiver(arg)
    for slot, arg in matched:
        if spec := _CALLBACKS.get(id(slot)):
            index, element = spec
            if not (site := _parameter(arg, index)):
                return None
            item = _source_element(scope, local, receiver, matched, element)
            if item and (item.receiver_type or item.inputs):
                return site, item
    return None


def _source_element(
    scope: PropNames,
    local: Exports,
    receiver: Receiver,
    matched: list[tuple[Parameter, list[Token]]],
    slot: Parameter,
) -> Declaration | None:
    """A named element type can select a different alias for the same function."""
    for key, typ in matched:
        if key is slot and not placeholder(typ):
            return explicit_alias(scope, local, typ) or scope.typed_value(typ, local)
    owner = receiver.declaration(scope, local)
    if not owner:
        return None
    if owner.components:
        return owner.components[0]
    if owner.value_shape and owner.value_shape.sequence:
        _, field = owner.value_shape.sequence
        if field and isinstance(field, str):
            return Declaration(False, receiver_type=field, data_result=True)
    return None

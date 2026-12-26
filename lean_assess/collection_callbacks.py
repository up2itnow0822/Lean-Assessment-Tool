"""Track a function passed to a callback as one element of a collection."""

from __future__ import annotations

from .identifiers import canonical
from .input_roles import lambda_binders
from .library import LIBRARY
from .model import Token
from .names import Exports, Parameter, Parameters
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


def _collection_slots() -> dict[int, int]:
    # Compare the original formal parameter, including after dot notation
    # supplies the receiver. A project is free to define its own "foldl".
    table = {}
    for owner in ("List", "Array", "Option", "Vector"):
        for method in _CALLS:
            decl = LIBRARY.declarations.get(owner + "." + method)
            if decl and decl.inputs:
                callback = next(p for p in decl.inputs if not p.implicit and not p.receiver)
                # foldl consumes the accumulator before the element.
                table[id(callback)] = int(method == "foldl")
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
) -> tuple[Token, Parameters] | None:
    """Find the binding site, so a later shadow with the same name stays independent."""
    site = None
    for slot, arg in matched:
        if slot.receiver:
            receiver = Receiver(arg)
        if (index := _CALLBACKS.get(id(slot))) is not None:
            site = _parameter(arg, index)
    if not site:
        return None
    owner = receiver.declaration(scope, local)
    if owner and owner.components and owner.components[0].inputs:
        return site, owner.components[0].inputs
    return None

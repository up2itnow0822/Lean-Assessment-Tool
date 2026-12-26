"""Identify the supplied receiver of a container method inside a type."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from typing import NamedTuple

from .application_terms import application_groups
from .case_terms import separate
from .case_values import subject
from .identifiers import canonical, first_component
from .library import LIBRARY
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .prop_types import PropNames
from .type_arguments import signature_of
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import literal_receiver

# The fallback is the last input and has the same type as the result.
# Identify the parameter itself so an unrelated method with the same name
# never supplies a guess. Dot notation retains it when removing the receiver.
_FALLBACKS = tuple(
    LIBRARY.declarations[name].inputs[-1]
    for name in (
        "Option.getD",
        "List.getD",
        "List.headD",
        "List.getLastD",
        "Array.getD",
        "Vector.getD",
        "Subarray.getD",
    )
)


_LOOKUPS = _FALLBACKS + tuple(
    LIBRARY.declarations[name].inputs[-1]
    for name in (
        "List.head",
        "List.getLast",
        "Array.back",
        "Option.get",
        "Vector.head",
        "Vector.back",
    )
)


def lookup_slots(slots: Parameters) -> bool:
    return bool(slots) and any(slots[-1] is key for key in _LOOKUPS)


def _element(
    scope: PropNames,
    env: Exports,
    receiver: list[Token],
    resolve: Callable[[list[Token]], Parameters],
) -> Parameters:
    term = ungroup(receiver)
    if not term:
        return ()
    if literal_receiver(scope, term):
        start = 2 if term[0].value == "#" else 1
        # Every element of a list or array has the same type.
        for item in separate(term[start:-1]):
            if inputs := resolve(item):
                return inputs
        return ()
    owner = subject(scope, env, term)
    if len(term) == 1:
        owner = env.get(first_component(canonical(term[0].value)), owner)
    return owner.components[0].inputs if owner.components else ()


def selected_inputs(
    scope: PropNames,
    env: Exports,
    slots: Parameters,
    matched: Iterable[tuple[Parameter, list[Token]]],
    receiver: list[Token],
    resolve: Callable[[list[Token]], Parameters],
) -> Parameters:
    """A fallback has the element type. A nonempty lookup takes a proof instead."""
    if any(p.receiver for p in slots):
        receiver = []
    for slot, arg in matched:
        if slot.receiver:
            receiver = arg
        if (
            slot is slots[-1]
            and any(slot is key for key in _FALLBACKS)
            and (inputs := resolve(arg))
        ):
            return inputs
    return _element(scope, env, receiver, resolve)


# The element of Option is in Type. Proofs inside the element still
# get their own, more specific argument roles.
def container_parameters(
    scope: PropNames, env: Exports, name: str, decl: Declaration
) -> Parameters:
    if name.removeprefix("_root_.") not in {"some", "Option.some"}:
        return ()
    if first_component(name) in env or scope._find(name, None):
        return ()
    sig = signature_of(name, decl)
    if not sig:
        return ()
    return tuple(Parameter(p.name, False, p.implicit, defaulted=False) for p in sig.slots)


class Access(NamedTuple):
    receiver: list[Token]
    slots: Parameters
    args: list[list[Token]]


def container_call(scope: PropNames, env: Exports, term: list[Token]) -> Access | None:
    """A grouped or piped receiver occupies one position even in a partial call."""
    if not any(t.value == "." for t in term):
        return None
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    dot = next((i for i in outer if term[i].value == "."), None)
    if not dot or dot + 1 >= len(term):
        return None
    field = canonical(term[dot + 1].value)
    if not scope.may_have_inputs(field):
        return None
    value = term[: dot - int(term[dot - 1].value == "|>")]
    if not value:
        return None
    owner = literal_receiver(scope, value) or subject(scope, env, value)
    if owner.witness or not (slots := scope.method(owner, field)):
        return None
    call = term[dot + 1 :]
    args = application_groups(call, group_indices(call, matching_pairs(call), 0, len(call)))
    return Access(value, slots, args[1:])

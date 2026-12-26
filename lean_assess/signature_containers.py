"""Identify the supplied receiver of a container method inside a type."""

from __future__ import annotations

from typing import NamedTuple

from .application_terms import application_groups
from .case_values import subject
from .identifiers import canonical, first_component
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .prop_types import PropNames
from .receiver_values import literal_receiver
from .type_arguments import signature_of
from .type_terms import group_indices, matching_pairs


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
    element: bool


def _returns_element(owner: Declaration, field: str) -> bool:
    return owner.receiver_type.removeprefix("_root_.") in {
        "List",
        "Array",
        "Option",
    } and field in {"getD", "headD", "getLastD"}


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
    return Access(value, slots, args[1:], _returns_element(owner, field))

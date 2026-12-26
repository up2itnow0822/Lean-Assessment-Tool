"""One layer of a typed collection returned by filterMap, flatMap or bind."""

from __future__ import annotations

from .application_terms import application
from .case_terms import separate
from .identifiers import first_component
from .library import LIBRARY
from .model import Token
from .names import Exports
from .type_terms import matching_pairs
from .value_scope import ValueScope, literal_receiver

_CONSTRUCTORS = {
    "Option": {"some", "Option.some"},
    "List": {"List.singleton"},
    "Array": {"Array.singleton"},
    "Vector": {"Vector.singleton"},
}


def standard(scope: ValueScope, local: Exports, name: str, owner: str) -> bool:
    """A local or project definition must never supply a built-in conversion."""
    key = name.removeprefix("_root_.")
    if key not in _CONSTRUCTORS.get(owner, ()) and key not in {"pure", "Pure.pure"}:
        return False
    return _available(scope, local, name)


def _available(scope: ValueScope, local: Exports, name: str) -> bool:
    first = first_component(name)
    if first in local or scope.section_variable(first):
        return False
    selected = scope._find(name, None)
    return selected is None or selected is LIBRARY.declarations.get(name.removeprefix("_root_."))


def _dot(term: list[Token], member: str) -> bool:
    return len(term) >= 2 and term[0].value == "." and term[1].value == member


def empty(scope: ValueScope, local: Exports, term: list[Token], owner: str) -> bool:
    """Only a known empty branch can be skipped when inferring an item type."""
    if not term:
        return False
    if owner == "Option":
        if len(term) == 2 and _dot(term, "none"):
            return True
        return (
            len(term) == 1
            and term[0].value.removeprefix("_root_.") in {"none", "Option.none"}
            and _available(scope, local, term[0].value)
        )
    if owner in {"Array", "List"} and len(term) == 2 + int(owner == "Array"):
        item = literal_receiver(scope, term)
        return bool(item and item.receiver_type == "_root_." + owner)
    return False


def unwrapped(
    scope: ValueScope, local: Exports, term: list[Token], owner: str
) -> list[list[Token]]:
    if owner in {"List", "Array"}:
        literal = literal_receiver(scope, term)
        if literal and literal.receiver_type == "_root_." + owner:
            return separate(term[2 if owner == "Array" else 1 : -1])
    if owner == "Vector" and _vector(scope, term):
        return separate(term[3:-1])
    if owner == "Option" and _dot(term, "some"):
        item = application(term[1:])
        return item.args if item and len(item.args) == 1 else []
    return _wrapped_call(scope, local, term, owner)


def _wrapped_call(
    scope: ValueScope, local: Exports, term: list[Token], owner: str
) -> list[list[Token]]:
    call = application(term)
    if not call:
        return []
    if standard(scope, local, call.name, owner) and len(call.args) == 1 + int(call.explicit):
        return [call.args[-1]]
    if (
        owner == "Option"
        and call.name.removeprefix("_root_.") == "Option.guard"
        and len(call.args) == 2 + int(call.explicit)
        and _available(scope, local, call.name)
    ):
        return [call.args[-1]]
    return []


def _vector(scope: ValueScope, term: list[Token]) -> bool:
    return (
        len(term) > 4
        and [t.value for t in term[:3]] == ["#", "v", "["]
        and matching_pairs(term).get(2) == len(term) - 1
        and not scope.notation.defines("#v[]")
    )

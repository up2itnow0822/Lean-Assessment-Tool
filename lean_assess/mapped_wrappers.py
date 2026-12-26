"""One layer of a typed collection returned by filterMap, flatMap or bind."""

from __future__ import annotations

from .application_terms import Call, application
from .case_terms import Arm, pattern_label, pattern_parts, separate
from .identifiers import canonical, first_component
from .library import LIBRARY
from .model import Token
from .names import Declaration, Exports
from .type_arguments import partition_arguments
from .type_terms import group_indices, ungroup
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
    if owner in {"Array", "List", "Vector"} and len(term) == 2 + int(owner != "List"):
        item = literal_receiver(scope, term)
        return bool(item and item.receiver_type == "_root_." + owner)
    return False


def _singleton(scope: ValueScope, local: Exports, term: list[Token]) -> bool:
    return (
        len(term) > 3
        and term[-3].value == "::"
        and empty(scope, local, term[-2:], "List")
        and not scope.operator_override("::")
    )


def unwrapped(
    scope: ValueScope, local: Exports, term: list[Token], owner: str
) -> list[list[Token]]:
    if owner == "List" and _singleton(scope, local, term):
        return [term[:-3]]
    if owner in {"List", "Array", "Vector"}:
        literal = literal_receiver(scope, term)
        if literal and literal.receiver_type == "_root_." + owner:
            return separate(term[1 if owner == "List" else 2 : -1])
    return _wrapped_call(scope, local, term, owner)


def _single_input(call: Call) -> list[list[Token]]:
    """Separate one constructor payload from a type argument, including named inputs."""
    named, args = partition_arguments(call.args)
    if call.explicit and "α" not in named:
        next(args, None)
    named.pop("α", None)
    values = [*args, *named.values()]
    return values if len(values) == 1 else []


def _wrapped_call(
    scope: ValueScope, local: Exports, term: list[Token], owner: str
) -> list[list[Token]]:
    if owner == "Option" and _dot(term, "some"):
        item = application(term[1:])
        return _single_input(item) if item else []
    call = application(term)
    if not call:
        return []
    if standard(scope, local, call.name, owner):
        return _single_input(call)
    if (
        owner == "Option"
        and call.name.removeprefix("_root_.") == "Option.guard"
        and len(call.args) == 2 + int(call.explicit)
        and _available(scope, local, call.name)
    ):
        return [call.args[-1]]
    return []


def projected_item(
    scope: ValueScope, term: list[Token], inner: list[Token], wrapper: str
) -> list[Token]:
    """Select a pair component or a standard, element-preserving method."""
    label = canonical(term[-1].value)
    if label in {"1", "2", "fst", "snd"}:
        items = separate(inner)
        if len(items) == 2:
            return items[int(label in {"2", "snd"})]
    if wrapper:
        owner = Declaration(False, receiver_type="_root_." + wrapper)
        member = scope._project(owner, label)
        if member.element_result == owner.receiver_type and not member.inputs:
            return inner
    return []


def matched_item(scope: ValueScope, local: Exports, arm: Arm) -> tuple[str, list[Token]] | None:
    """A single some pattern binds the item, never the enclosing Option."""
    if len(arm.subjects) != 1 or len(arm.alternatives) != 1 or len(arm.alternatives[0]) != 1:
        return None
    owner, fields = pattern_parts(arm.alternatives[0][0])
    if len(fields) != 1 or not standard(scope, local, owner, "Option"):
        return None
    if not (name := pattern_label(ungroup(fields[0]))):
        return None
    items = unwrapped(scope, local, ungroup(arm.subjects[0]), "Option")
    return (canonical(name.value), items[0]) if len(items) == 1 else None


def piped_method(scope: ValueScope, term: list[Token], pairs: dict[int, int]) -> int:
    """In xs.map f |>.map g the whole application is the second receiver."""
    if not any(t.value == "|>" for t in term) or scope.notation.defines("|"):
        return 0
    for i in reversed(group_indices(term, pairs, 0, len(term))):
        if term[i].value == "|>":
            return i if i + 2 < len(term) and term[i + 1].value == "." else 0
    return 0

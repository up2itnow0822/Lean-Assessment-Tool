"""Associate a constructor pattern with the typed components of its subject."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace

from .application_terms import Call, atomic_arguments
from .case_terms import pattern_label, pattern_parts
from .identifiers import canonical
from .model import Token
from .names import Declaration, Exports
from .type_arguments import matched_operands, signature_of
from .type_terms import ungroup
from .typed_aliases import called_alias
from .value_scope import ValueScope

# Only the core constructors below carry their type arguments injectively.
# A reducible user function can wrap or discard its parameter entirely.
CONSTRUCTORS = {
    "PLift.up": "PLift",
    "ULift.up": "ULift",
    "some": "Option",
    "Option.some": "Option",
    "Prod.mk": "Prod",
    "PProd.mk": "PProd",
    "Sum.inl": "Sum",
    "Sum.inr": "Sum",
    "PSum.inl": "PSum",
    "PSum.inr": "PSum",
    "List.cons": "List",
}
FAMILIES = set(CONSTRUCTORS.values()) | {"Array"}

_UNKNOWN = Declaration(False)
_DATA = Declaration(False, data_result=True)
_PROOF = Declaration(False, witness=True)


def _container(name: str, fields: list[Declaration]) -> Declaration:
    return Declaration(False, receiver_type=name, data_result=True, components=tuple(fields))


def _items(value: Declaration, tag: str, size: int) -> tuple[Declaration, ...]:
    if tag == "@":
        return (value,) * size
    owner = value.receiver_type.removeprefix("_root_.")
    fields = value.components
    if owner in {"Sum", "PSum"}:
        index = int(tag.rpartition(".")[-1] == "inr")
        return fields[index : index + 1]
    if owner == "List":
        item = fields[0] if fields else _DATA
        return (item, value) if tag in {"::", "List.cons", "cons"} else (item,) * size
    if len(fields) == size:
        return fields
    if owner in {"Prod", "Option", "ULift"}:
        return (_DATA,) * size
    if owner == "Subtype":
        return _DATA, _PROOF
    return ()


_ELEMENT = {"head!", "getLast!", "back!", "get!", "headD", "getD", "getLastD"}
_OPTION = {"head?", "getLast?", "back?"}
# The element follows only after its index or nonempty proof is supplied.
_REQUIRED = {"List": {"head", "getLast", "get"}, "Array": {"back"}, "Option": {"get"}}


def _sequence(value: Declaration, name: str) -> Declaration:
    # List and Array elements live in Type. A lifted element can itself
    # contain a proof, so preserve its fields for subsequent projections.
    item = value.components[0] if value.components else _DATA
    if not item.data_result:
        item = replace(item, data_result=True)
    return _container("Option", [item]) if name in _OPTION | {"?"} else item


def _element(owner: str, name: str) -> bool:
    if owner == "Option":
        return name in {"getD", "get!", "get"}
    return owner in {"List", "Array"} and name in _ELEMENT | _OPTION | _REQUIRED[owner]


def _field(value: Declaration, name: str) -> Declaration:
    owner = value.receiver_type.removeprefix("_root_.")
    if _element(owner, name):
        return _sequence(value, name)
    if owner in {"PProd", "Prod"} and name in {"fst", "snd", "1", "2"}:
        index = int(name in {"snd", "2"})
        if len(value.components) >= 2:
            return value.components[index]
        if owner == "Prod":
            return _DATA
    if owner in {"PLift", "ULift"} and name in {"1", "down"} and value.components:
        return value.components[0]
    if owner == "Subtype":
        return {"1": _DATA, "val": _DATA, "2": _PROOF, "property": _PROOF}.get(name, _UNKNOWN)
    return _UNKNOWN


_FIELDS = {
    "List": _ELEMENT | _OPTION | _REQUIRED["List"],
    "Array": _ELEMENT | _OPTION | _REQUIRED["Array"],
    "Option": {"getD", "get!", "get"},
    "Prod": {"fst", "snd"},
    "PProd": {"fst", "snd"},
    "ULift": {"down"},
    "PLift": {"down"},
    "Subtype": {"val", "property"},
}


def accessor_arguments(
    owner: str, field: str, args: list[list[Token]]
) -> tuple[list[Token], list[list[Token]]] | None:
    """Return the receiver and any arguments passed to the selected value."""
    sig = signature_of(f"{owner}.{field}", None)
    if not sig:
        return (args[0], []) if len(args) == 1 else None
    pairs = list(matched_operands(sig.slots, args, False))
    explicit = [value for slot, value in pairs if not slot.implicit]
    if not explicit or len(explicit) != sum(not slot.implicit for slot in sig.slots):
        return None
    return explicit[0], args[len(pairs) :]


def after_select(
    scope: ValueScope, field: Declaration, rest: list[list[Token]]
) -> Declaration | None:
    """In xs.head h n, h belongs to head and n belongs to the function it returned."""
    if not rest:
        return field
    if field.inputs and atomic_arguments(rest):
        return called_alias(scope, field, Call("", rest, False))
    return None


def select(
    scope: ValueScope, value: Declaration, fields: list[str], arguments: list[list[Token]]
) -> Declaration | None:
    """A partial getter still needs an argument before it yields its element."""
    if not fields:
        return None
    for name in fields[:-1]:
        value = _field(value, name)
    last = fields[-1]
    owner = value.receiver_type.removeprefix("_root_.")
    needed = 0
    if _element(owner, last):
        if sig := signature_of(f"{owner}.{last}", None):
            # Method notation has supplied the first explicit input already.
            needed = sum(not slot.implicit for slot in sig.slots) - 1
        elif arguments or last in {"headD", "getD", "getLastD", "get!"} | _REQUIRED.get(
            owner, set()
        ):
            return None
    if len(arguments) < needed:
        return None
    return after_select(scope, _field(value, last), arguments[needed:])


def _is_label(p: list[Token]) -> bool:
    return len(p) > 3 and p[0].value == "(" and p[2].value == ":="


def _labeled(
    field: Declaration, tag: str, parts: list[list[Token]]
) -> list[tuple[list[Token], Declaration]]:
    owner = field.receiver_type.removeprefix("_root_.")
    if owner not in FAMILIES | {"Subtype"}:
        return []
    explicit = tag.startswith("@") and tag != "@"
    if not explicit and not any(map(_is_label, parts)):
        return []
    ctor = tag.removeprefix("@").removeprefix("_root_.")
    name = ctor if "." in ctor else owner + "." + ctor
    if not (sig := signature_of(name, None)):
        return []
    labels = [s.name for s in sig.slots if not s.implicit]
    values = _items(field, ctor, len(labels))
    by_name = dict(zip(labels, values, strict=False))
    return [
        (child, by_name.get(slot.name, _UNKNOWN))
        for slot, child in matched_operands(sig.slots, parts, explicit)
    ]


def _children(
    field: Declaration, tag: str, parts: list[list[Token]]
) -> Iterator[tuple[list[Token], Declaration]]:
    """Reserve labelled constructor positions before consuming ordinary patterns."""
    if tag == "{":
        for part in parts:
            if part:
                yield part, _field(field, canonical(part[0].value))
        return
    if labeled := _labeled(field, tag, parts):
        yield from labeled
        return
    fields = _items(field, tag, len(parts))
    for i, child in enumerate(parts):
        yield child, fields[i] if i < len(fields) else _UNKNOWN


def _introduce(pattern: list[Token], value: Declaration, bound: Exports) -> None:
    """Even an unknown field shadows an outer declaration with the same name."""
    pending = [(pattern, value)]
    while pending:
        part, field = pending.pop()
        term = ungroup(part)
        if label := pattern_label(term):
            bound[canonical(label.value)] = field
        else:
            tag, parts = pattern_parts(term)
            pending.extend(_children(field, tag, parts))


def _plain_value(value: Declaration) -> bool:
    return (
        not value.components
        and not value.inputs
        and not value.witness
        and not value.predicate
        and (not value.arity or value.arity.accepts(0))
    )


def same_receiver(parts: tuple[Declaration, ...]) -> bool:
    """Compare the type and remaining inputs, ignoring the origin of plain values."""
    first = parts[0]
    # Avoid structural equality on containers. They can share subtrees.
    if any(v.components or v.receiver_type != first.receiver_type for v in parts):
        return False
    if first.inputs:
        return all(not v.witness and v.inputs == first.inputs for v in parts)
    if not first.receiver_type:
        return False
    return all(v == first for v in parts) or all(map(_plain_value, parts))

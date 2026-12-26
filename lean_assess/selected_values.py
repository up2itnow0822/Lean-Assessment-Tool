"""Select a field or element and preserve the type until its own arguments arrive."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, atomic_arguments
from .case_fields import _FIELDS, _UNKNOWN, _element, _field
from .collection_types import transformed
from .library import LIBRARY
from .mapped_aliases import explicit_alias
from .mapped_wrappers import available
from .model import Token
from .names import Arity, Declaration, Exports, member_owners
from .operand_types import Application, layouts, match_layout
from .type_arguments import matched_operands, signature_of
from .type_terms import CONTAINERS
from .typed_aliases import called_alias, method_value
from .value_scope import ValueScope


def core_value(scope: ValueScope, value: Declaration) -> Declaration:
    """Look through a collection abbreviation only when reading a core operation."""
    if not value.receiver_type or value.receiver_type.removeprefix("_root_.") in CONTAINERS:
        return value
    for target in member_owners(scope._find, value.receiver_type):
        if target.removeprefix("_root_.") in CONTAINERS:
            return replace(value, receiver_type=target)
    return value


def after_select(
    scope: ValueScope, field: Declaration, rest: list[list[Token]]
) -> Declaration | None:
    """In xs.head h n, h belongs to head and n belongs to the function it returned."""
    if not rest:
        return field
    if field.inputs and atomic_arguments(rest):
        return called_alias(scope, field, Call("", rest, False))
    return None


def _pending(name: str, field: Declaration, missing: list[int]) -> Declaration | None:
    """A grouped or saved getter may receive its nonempty proof or index later."""
    fn = LIBRARY.declarations.get(name)
    if not field.inputs or not fn or not fn.inputs or max(missing) >= len(fn.inputs):
        return None
    before = tuple(replace(fn.inputs[i], implicit=False, receiver=False) for i in missing)
    return replace(field, inputs=before + field.inputs, arity=Arity(len(before), len(before)))


def _element_result(
    scope: ValueScope, env: Exports, value: Declaration, name: str, args: Application
) -> Declaration | None:
    if written := explicit_alias(scope, env, args.result_type(layouts()[name])):
        value = replace(value, components=(written,))
    field = _field(value, name.rpartition(".")[2])
    if args.missing:
        return None if args.rest else _pending(name, field, args.missing)
    return after_select(scope, field, args.rest)


def _plain_field(
    scope: ValueScope, call: Call, resolve: Callable[[list[Token]], Declaration]
) -> Declaration | None:
    """Products and lifts do not need a collection signature."""
    owner, _, field = call.name.rpartition(".")
    if sig := signature_of(call.name, None):
        pairs = list(matched_operands(sig.slots, call.args, call.explicit))
        supplied = [value for slot, value in pairs if not slot.implicit]
        if len(supplied) != 1:
            return None
        token, rest = supplied[0], call.args[len(pairs) :]
    elif len(call.args) == 1:
        token, rest = call.args[0], []
    else:
        return None
    receiver = resolve(token)
    if receiver.receiver_type.removeprefix("_root_.") != owner:
        return None
    return after_select(scope, _field(receiver, field), rest)


def accessor(
    scope: ValueScope, env: Exports, call: Call, resolve: Callable[[list[Token]], Declaration]
) -> Declaration | None:
    """Recognize the exact core accessor in prefix notation, including @ applications."""
    key = call.name.removeprefix("_root_.")
    owner, _, field = key.rpartition(".")
    if field not in _FIELDS.get(owner, ()) or not available(scope, env, call.name):
        return None
    if not _element(owner, field):
        return _plain_field(scope, call._replace(name=key), resolve)
    sig = layouts()[key]
    if not (args := match_layout(sig, call, None)):
        return None
    # The first explicit input to each of these getters is its receiver.
    slot = next(i for i, entry in enumerate(sig.slots) if not entry.implicit)
    token = next((a.term for a in args.values if a.position == slot), [])
    if not token:
        return None
    receiver = core_value(scope, resolve(token))
    if receiver.receiver_type.removeprefix("_root_.") != owner:
        return None
    return _element_result(scope, env, receiver, key, args)


def select(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    fields: list[str],
    arguments: list[list[Token]],
) -> Declaration | None:
    """An ordinary dotted chain and an explicitly grouped one take the same path."""
    if not fields or len(fields) > 24:
        return None
    for label in fields[:-1]:
        result = _last(scope, env, value, label, [])
        if not result or result is _UNKNOWN or result.arity and result.arity.required:
            return None
        value = result
    return _last(scope, env, value, fields[-1], arguments)


def _last(
    scope: ValueScope, env: Exports, value: Declaration, path: str, arguments: list[list[Token]]
) -> Declaration | None:
    if value.receiver_type:
        method = scope._project(value, path)
        call = Call(path, arguments, False)
        if (value.components or method.result_element_inputs) and (
            item := transformed(scope, env, call, method, value)
        ):
            return item
        if result := method_value(scope, method, call):
            return result
    receiver = core_value(scope, value)
    owner = receiver.receiver_type.removeprefix("_root_.")
    if _element(owner, path):
        key = owner + "." + path
        args = match_layout(layouts()[key], Call(key, arguments, False), [])
        return _element_result(scope, env, receiver, key, args) if args else None
    return after_select(scope, _field(value, path), arguments)

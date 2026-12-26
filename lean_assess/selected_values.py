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
from .type_terms import CONTAINERS, ungroup
from .typed_aliases import called_alias, method_value
from .value_scope import ValueScope

Reader = Callable[[list[Token]], Declaration]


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
    if not field.inputs and not field.receiver_type:
        return None
    if not fn or not fn.inputs or max(missing) >= len(fn.inputs):
        return None
    before = tuple(replace(fn.inputs[i], implicit=False, receiver=False) for i in missing)
    return replace(field, inputs=before + field.inputs, arity=Arity(len(before), len(before)))


def _fallback(
    name: str, args: Application, field: Declaration, resolve: Reader | None
) -> Declaration:
    """A projected method may wait for the type of a fallback argument."""
    if not resolve or not field.deferred_projection:
        return field
    target = layouts()[name].result
    for arg in args.values:
        if arg.implicit or arg.typ != target:
            continue
        term = ungroup(arg.term)
        if not term or term[0].value == "by":
            continue
        given = resolve(arg.term)
        if given.receiver_type and given.inputs == field.inputs and not given.witness:
            return replace(given, deferred_projection=given.deferred_projection or "fallback")
    return field


def _element_result(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    name: str,
    args: Application,
    resolve: Reader | None,
) -> Declaration | None:
    if written := explicit_alias(scope, env, args.result_type(layouts()[name])):
        value = replace(value, components=(written,))
    field = _field(value, name.rpartition(".")[2])
    if args.missing:
        return None if args.rest else _pending(name, field, args.missing)
    return after_select(scope, _fallback(name, args, field, resolve), args.rest)


def _plain_field(scope: ValueScope, call: Call, resolve: Reader) -> Declaration | None:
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


def _projected_field(
    scope: ValueScope, env: Exports, call: Call, key: str, resolve: Reader
) -> Declaration | None:
    """An explicitly typed product projection can name the resulting callable."""
    if key.startswith("Prod.") and (signature := layouts().get(key)):
        match = match_layout(signature, call, None)
        if (
            match
            and not match.missing
            and (given := explicit_alias(scope, env, match.result_type(signature)))
        ):
            return after_select(scope, given, match.rest)
    return _plain_field(scope, call._replace(name=key), resolve)


def accessor(scope: ValueScope, env: Exports, call: Call, resolve: Reader) -> Declaration | None:
    """Recognize the exact core accessor in prefix notation, including @ applications."""
    key = call.name.removeprefix("_root_.")
    owner, _, field = key.rpartition(".")
    if field not in _FIELDS.get(owner, ()) or not available(scope, env, call.name):
        return None
    if not _element(owner, field):
        return _projected_field(scope, env, call, key, resolve)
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
    return _element_result(scope, env, receiver, key, args, resolve)


def select(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    fields: list[str],
    arguments: list[list[Token]],
    resolve: Reader | None = None,
) -> Declaration | None:
    """An ordinary dotted chain and an explicitly grouped one take the same path."""
    if not fields or len(fields) > 24:
        return None
    for label in fields[:-1]:
        result = _last(scope, env, value, label, [])
        if not result or result is _UNKNOWN or result.arity and result.arity.required:
            return None
        value = result
    return _last(scope, env, value, fields[-1], arguments, resolve)


def _last(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    path: str,
    arguments: list[list[Token]],
    resolve: Reader | None = None,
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
        return _element_result(scope, env, receiver, key, args, resolve) if args else None
    return after_select(scope, _field(value, path), arguments)

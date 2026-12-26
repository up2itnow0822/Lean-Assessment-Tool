"""Recover homogeneous function signatures before saving a list, array or option."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, application
from .case_fields import _element, _field
from .case_terms import separate
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component, parent_name
from .input_links import as_value
from .library import LIBRARY
from .mapped_aliases import ElementSource, map_types, mapped_alias, partial_map, receiver_first
from .mapped_calls import apply_inputs
from .mapped_types import TRANSFORM_NAMES, TRANSFORMS, Mapping, mapped_inputs, receiver_mapper
from .model import Token
from .names import Arity, Declaration, Exports, Parameter, Parameters, Shape
from .operand_types import Application, layouts, match_layout
from .sequence_literals import PREFIXES, opener
from .type_ascriptions import ascribed_domain, shown_domain
from .type_terms import CONTAINERS, ungroup
from .value_constraints import named_result
from .value_scope import ValueScope, complete_application, literal_receiver

_SOME = {"some", "Option.some", "_root_.Option.some"}
_INITIALIZERS = {"(", "[", *PREFIXES, "show"} | _SOME


def _element_layout(scope: ValueScope, field: Declaration) -> tuple[Declaration, Shape | None]:
    """Keep an inline product's component types as well as its callable getter."""
    if field.inputs:
        return field, None
    layout = field.value_shape
    if layout and layout.product and not field.receiver_type:
        field = replace(field, receiver_type="_root_.Prod")
    if not layout and field.receiver_type:
        layout = scope._head(field.receiver_type, None).shape
    return field, layout


def pending_getter(
    scope: ValueScope, name: str, field: Declaration, missing: list[int]
) -> Declaration | None:
    """A grouped or saved getter may receive its nonempty proof or index later."""
    fn = LIBRARY.declarations.get(name)
    field, layout = _element_layout(scope, field)
    if not field.inputs and not field.receiver_type and field.deferred_projection != "constructor":
        return None
    if not fn or not fn.inputs or max(missing) >= len(fn.inputs):
        return None
    # Only an input with the getter's own result type takes the element
    # layout. An earlier index or nonempty proof keeps its original role.
    sig = layouts()[name]
    before = tuple(
        replace(
            fn.inputs[i],
            implicit=False,
            receiver=False,
            shape=layout if sig.slots[i].typ == sig.result else fn.inputs[i].shape,
            element_default=bool(field.deferred_projection and sig.slots[i].typ == sig.result),
        )
        for i in missing
    )
    return replace(field, inputs=before + field.inputs, arity=Arity(len(before), len(before)))


def pending_projection(name: str, args: Application, field: Declaration) -> Declaration | None:
    """After @Prod.fst A B only the pair is missing, before any inputs of A."""
    if args.rest or len(args.missing) != 1:
        return None
    slot = layouts()[name].slots[args.missing[0]]
    if slot.implicit:
        return None
    before = (Parameter(slot.name, False, defaulted=False),)
    return replace(field, inputs=before + field.inputs, arity=Arity(1, 1))


def _getter(scope: ValueScope, local: Exports, key: str, method: Declaration) -> Declaration | None:
    """A saved [xs.getD] retains the getter's pending index and fallback."""
    path = parent_name(key)
    if not path or not method.inputs:
        return None
    owner = scope._head(path, local)
    label = key[len(path) + 1 :]
    family = owner.receiver_type.removeprefix("_root_.")
    if not owner.components or not _element(family, label):
        return None
    name = family + "." + label
    if LIBRARY.declarations.get(name) is not method:
        return None
    args = match_layout(layouts()[name], Call(name, [], False), [])
    if not args or not args.missing:
        return None
    return pending_getter(scope, name, _field(owner, label), args.missing)


def _with_element(
    scope: ValueScope, owner: Declaration, entries: list[list[Token]], local: Exports
) -> Declaration | None:
    for entry in entries:
        head = ungroup(entry)
        explicit = len(head) == 2 and head[0].value == "@"
        if len(head) == 1 + int(explicit) and head[-1].kind == "ident":
            key = canonical(head[-1].value)
            element = scope._head(key, local)
            if not explicit and (
                stored := _getter(scope, local, key, element) or named_result(scope, element, 0)
            ):
                return replace(owner, data_result=True, components=(stored,))
            inputs = as_value(element.inputs, explicit)
        else:
            inputs = Mapping(scope, local, None).read(entry)
        if inputs:
            return replace(owner, data_result=True, components=(Declaration(False, inputs=inputs),))
    return None


def list_value(
    scope: ValueScope, term: list[Token], local: Exports, *, keep_plain: bool = True
) -> Declaration | None:
    if not term or term[0].value not in {"[", *PREFIXES}:
        return None
    if not (owner := literal_receiver(scope, term)):
        return None
    if len(term) <= DOMAIN_LIMIT:
        start = opener(term) + 1
        if result := _with_element(scope, owner, separate(term[start:-1]), local):
            return result
    return replace(owner, data_result=True) if keep_plain else None


def collection_value(
    scope: ValueScope,
    rhs: list[Token],
    env: Exports | None,
    bind: Callable[[list[Token], Exports], Declaration],
) -> Declaration | None:
    """Preserve a known element signature before a collection is saved."""
    if not 1 <= len(rhs) <= DOMAIN_LIMIT:
        return None
    local = env or {}
    term = ungroup(rhs)
    if rhs[0].value in _INITIALIZERS:
        if domain := ascribed_domain(rhs) or shown_domain(term):
            item = bind(domain, local)
            return item if item.components or item.value_shape else None
        if result := _untyped(scope, term, local):
            return result
    return _copy(scope, term, local) or _application(scope, term, local)


def _copy(scope: ValueScope, term: list[Token], local: Exports) -> Declaration | None:
    if len(term) != 1 or term[0].kind != "ident":
        return None
    named = scope._head(canonical(term[0].value), local)
    return named if named.value_shape and not named.inputs else None


def _application(scope: ValueScope, term: list[Token], local: Exports) -> Declaration | None:
    if not term or term[0].kind != "ident" and term[0].value != "@":
        return None
    name = canonical(term[0].value)
    if "." not in name and name not in local and name != "@" and not scope.may_have_inputs(name):
        return None
    if call := application(term):
        decl = scope._head(call.name, local)
        if decl.result_element_inputs or "." in call.name:
            return transformed(scope, local, call, decl)
    return None


def _untyped(scope: ValueScope, term: list[Token], local: Exports) -> Declaration | None:
    if term and term[0].value in _SOME:
        if first_component(term[0].value) in local or scope._visible(term[0].value):
            return None
        return _with_element(
            scope, Declaration(False, receiver_type="_root_.Option"), [term[1:]], local
        )
    return list_value(scope, term, local, keep_plain=False) or _converted(scope, local, term)


def _converted(scope: ValueScope, local: Exports, term: list[Token]) -> Declaration | None:
    """A projection like #[fee].toVector changes the owner but keeps the element."""
    if len(term) < 5 or term[-2].value != "." or term[-1].kind != "ident":
        return None
    owner = list_value(scope, term[:-2], local, keep_plain=False)
    if not owner:
        return None
    method = scope._project(owner, canonical(term[-1].value))
    if not method.element_result or method.inputs:
        return None
    return replace(owner, receiver_type=method.element_result)


def _source_collection(
    scope: ValueScope,
    local: Exports,
    value: list[Token],
    depth: int,
) -> Declaration | None:
    """Follow the receiver of a prefix call, including an inner map."""
    term = ungroup(value)
    if len(term) == 1 and term[0].kind == "ident":
        return scope._head(canonical(term[0].value), local)
    if depth >= 12 or len(term) > DOMAIN_LIMIT:
        return None
    if call := application(term):
        decl = scope._head(call.name, local)
        if item := transformed(
            scope,
            local,
            call,
            decl,
            resolve=lambda value: _source_collection(scope, local, value, depth + 1),
        ):
            return item
    return _untyped(scope, term, local)


def _inputs(owner: Declaration | None) -> Parameters:
    return owner.components[0].inputs if owner and owner.components else ()


def _maker_inputs(
    scope: ValueScope, local: Exports, call: Call, method: Declaration, owner: Declaration | None
) -> Parameters:
    """In dot notation the receiver has already filled its parameter."""
    if owner is not None:
        return scope.method(owner, call.name)
    if (
        "." in call.name
        and any(p.receiver for p in method.inputs)
        and scope._find(call.name, None) is not method
    ):
        return scope.call(call.name, local)
    return method.inputs


def _produced(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None,
) -> Declaration | None:
    """A call producing a collection supplies its own arguments before any lookup."""
    slots = _maker_inputs(scope, local, call, method, owner)
    if not slots or complete_application(slots, call.args, call.explicit):
        if not slots and call.args:
            return None
        element = Declaration(
            False, inputs=method.result_element_inputs, receiver_type=method.element_type
        )
        target = method.receiver_type
        if target.removeprefix("_root_.") not in CONTAINERS:
            target = scope._head(target, None).function_result or target
        return Declaration(False, data_result=True, receiver_type=target, components=(element,))
    # A saved partial application can finish later. Keep the element
    # signature separate until the last required input has been supplied.
    if rest := apply_inputs(slots, call):
        count = sum(not p.implicit for p in rest)
        return replace(method, inputs=rest, arity=Arity(count, count))
    return None


def method_owner(scope: ValueScope, base: Declaration, path: str) -> Declaration:
    """Use the result of each preceding projection, as in (xs).swapped.map."""
    prefix = parent_name(path)
    return scope._project(base, prefix) if prefix else base


def _identity(scope: ValueScope, local: Exports, mapper: list[Token]) -> bool:
    return len(mapper) == 1 and scope.operation(canonical(mapper[0].value), local) == "id"


def _remaining_receiver(scope: ValueScope, local: Exports, call: Call) -> Parameter | None:
    """In a partially applied map the last explicit parameter is the collection."""
    plain = [p for p in scope.call(call.name, local) if not p.implicit]
    if len(plain) == 2 and plain[-1].receiver:
        return replace(plain[-1], receiver=False)
    return None


def _pending(
    scope: ValueScope, local: Exports, call: Call, method: Declaration
) -> Declaration | None:
    """A saved `List.map f` needs its receiver before yielding a collection."""
    transform = TRANSFORMS.get(id(method))
    if not transform or not call.args:
        return None
    if not (slot := _remaining_receiver(scope, local, call)):
        return None
    result, wrapper = transform
    given, output = partial_map(scope, local, call, TRANSFORM_NAMES[id(method)], wrapper)
    if not given:
        return None
    mapper = ungroup(given)
    slots = output.inputs if output else mapped_inputs(scope, local, mapper, (), wrapper)
    if not slots and (wrapper or not _identity(scope, local, mapper)):
        return None
    return Declaration(
        False,
        receiver_type=result,
        inputs=(slot,),
        arity=Arity(1, 1),
        result_element_inputs=slots,
        element_type=output.receiver_type if output else "",
        element_result="" if slots else result,
    )


def _constraints(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None,
    parts: tuple[list[Token], list[Token]] | None,
) -> tuple[Declaration | None, Declaration | None]:
    """A dot call supplies one receiver outside the written argument list."""
    key = TRANSFORM_NAMES.get(id(method), method.element_operation)
    dot = (
        not parts[0]
        if parts and method.inputs
        else owner is not None or call.name.removeprefix("_root_.") != key
    )
    return map_types(scope, local, call, key, dot)


def transformed(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None = None,
    resolve: Callable[[list[Token]], Declaration | None] | None = None,
) -> Declaration | None:
    """Read the element type produced by a fully applied library method."""
    if method.result_element_inputs and not method.data_family:
        return _produced(scope, local, call, method, owner)
    result, wrapper = TRANSFORMS.get(id(method), (method.element_result, ""))
    if not result:
        return None
    if method.receiver_type and not call.args and method.components:
        return Declaration(
            False, data_result=True, receiver_type=result, components=method.components
        )
    parts = receiver_mapper(scope, local, call, method, owner)
    source, output = _constraints(scope, local, call, method, owner, parts)
    if output:
        return Declaration(False, data_result=True, receiver_type=result, components=(output,))
    if not parts:
        return _pending(scope, local, call, method) if owner is None else None
    value, mapper = parts
    if source:
        owner = Declaration(False, components=(source,))
    else:
        owner = _origin(scope, local, owner, call, value, resolve)
    incoming = ElementSource(owner, source is not None or receiver_first(method))
    return _mapped_value(scope, local, incoming, mapper, result, wrapper)


def _origin(
    scope: ValueScope,
    local: Exports,
    owner: Declaration | None,
    call: Call,
    receiver: list[Token],
    resolve: Callable[[list[Token]], Declaration | None] | None,
) -> Declaration | None:
    """In a direct method call the receiver may be part of the dotted name."""
    if receiver:
        return resolve(receiver) if resolve else _source_collection(scope, local, receiver, 0)
    return owner or scope._head(parent_name(call.name), local)


def _mapped_value(
    scope: ValueScope,
    local: Exports,
    source: ElementSource,
    mapper: list[Token],
    result: str,
    wrapper: str,
) -> Declaration:
    if (alias := mapped_alias(scope, local, mapper, source, wrapper)) and (
        alias.inputs or alias.receiver_type or alias.deferred_projection == "constructor"
    ):
        return Declaration(False, data_result=True, receiver_type=result, components=(alias,))
    inputs = _inputs(source.owner)
    if mapper:
        inputs = mapped_inputs(scope, local, mapper, inputs, wrapper)
    # A map can produce a non-callable value. The collection type is
    # still known, so a following .getD can be read in its own scope.
    items = (Declaration(False, inputs=inputs),) if inputs else ()
    return Declaration(False, data_result=True, receiver_type=result, components=items)

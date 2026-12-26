"""Keep the namespace of a function stored inside a homogeneous collection."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import NamedTuple

from .application_terms import Call, Inputs, application, placeholder
from .case_terms import Arm, alternatives, bound_labels, separate
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component
from .input_roles import lambda_binders
from .lambda_applications import invoke
from .local_converters import converter
from .mapped_calls import forwarded
from .mapped_wrappers import empty, standard, unwrapped
from .model import Token
from .names import Declaration, Exports
from .operand_types import layouts, match_layout
from .signature_terms import annotated, tactic_result
from .specialization import callback_parts
from .type_terms import Binding, arrow_domains, local_binding, matching_pairs, ungroup
from .typed_aliases import called_alias, dot_result, method_value
from .value_constraints import (
    ascribed,
    branch_type,
    explicit_alias,
    given_type,
    identity_type,
    named_result,
)
from .value_scope import ValueScope, complete_application


def map_types(
    scope: ValueScope, local: Exports, call: Call, key: str, dot: bool
) -> tuple[Declaration | None, Declaration | None]:
    """A named result takes priority. A written input constrains the mapper itself."""
    if not key or not (signature := layouts().get(key)) or not call.args:
        return None, None
    match = match_layout(signature, call._replace(name=key), [] if dot else None)
    if not match or match.missing or match.rest:
        return None, None
    incoming = match.receiver_element(key.rpartition(".")[0])
    return explicit_alias(scope, local, incoming), explicit_alias(
        scope, local, match.result_type(signature)
    )


def _forwarding(fn: Declaration) -> bool:
    """The only explicit input has exactly the polymorphic result type."""
    sig = fn.type_arguments
    if not sig or not sig.direct_result:
        return False
    items = [p for p in sig.slots if not p.implicit]
    return len(items) == 1 and not items[0].nested and items[0].variable == sig.direct_result


class ElementSource(NamedTuple):
    owner: Declaration | None
    fixed: bool


def receiver_first(method: Declaration) -> bool:
    """In Option.bind the receiver is read before the callback, unlike List.map."""
    first = next((p for p in method.inputs if not p.implicit), None)
    return bool(first and first.receiver)


def _later(value: Declaration | None, delayed: bool) -> Declaration | None:
    if value and value.receiver_type and delayed:
        return replace(value, deferred_projection="method")
    return value


def _body(
    scope: ValueScope,
    local: Exports,
    part: list[Token],
    item: Declaration | None,
    wrapper: str,
    fixed: bool,
) -> Declaration | None:
    if not (parts := callback_parts(part)):
        return None
    header, body = parts
    fields = lambda_binders(header)
    if len(fields) != 1:
        return None
    name, domain = fields[0]
    if domain:
        declared = scope.binding(domain, local)
        item = named_result(scope, declared, 0) or declared
    elif item and not (fixed or item.deferred_projection):
        item = replace(item, deferred_projection="parameter")
    inner = local if name == "_" else local | {name: item or Declaration(False)}
    value = _read(scope, inner, body, wrapper, 0)
    if value and value.deferred_projection == "parameter":
        # The collection now supplies any unconstrained parameter.
        return replace(value, deferred_projection=None)
    return value


def _agreement(
    scope: ValueScope, results: Iterator[Declaration | None], postponed: bool = False
) -> Declaration | None:
    """A concrete arm can fix the type before a projection on an inferred binder."""
    values = []
    for value in results:
        if not value or not value.receiver_type:
            return None
        values.append(value)
    if not values:
        return None
    first = values[0]
    if len(values) == 1:
        return _later(first, postponed)
    if chosen := branch_type(scope, values):
        return _later(first, True) if postponed else chosen
    if all(v.receiver_type == first.receiver_type and v.inputs == first.inputs for v in values):
        return _later(first, postponed)
    return None


def _written(scope: ValueScope, env: Exports, typ: list[Token], wrapper: str) -> Declaration | None:
    if not wrapper:
        return explicit_alias(scope, env, typ)
    typed = scope.binding(typ, env)
    if typed.receiver_type.removeprefix("_root_.") == wrapper and typed.components:
        return typed.components[0]
    return None


def _bound(
    scope: ValueScope, env: Exports, binding: Binding, wrapper: str, depth: int
) -> Declaration | None:
    name, head, domain, rhs, body = binding
    if not name or head:
        return None
    value = converter(
        scope,
        env,
        domain,
        rhs,
        lambda local, term: _read(scope, local, term, "", depth + 1),
    )
    return _read(scope, env | {name: value or Declaration(False)}, body, wrapper, depth + 1)


def _fixed_inputs(env: Exports) -> Exports:
    """The caller has supplied its input type by the time a tactic runs."""
    return {
        k: replace(v, deferred_projection=None) if v.deferred_projection == "parameter" else v
        for k, v in env.items()
    }


def _ascribed(
    scope: ValueScope, env: Exports, tokens: list[Token], typ: list[Token], wrapper: str, depth: int
) -> Declaration | None:
    written = _written(scope, env, typ, wrapper)
    if not written or wrapper:
        return written
    return ascribed(
        scope,
        env,
        tokens,
        written,
        lambda t: _read(scope, env, t, "", depth + 1) or Declaration(False),
    )


def _read(
    scope: ValueScope, env: Exports, tokens: list[Token], wrapper: str, depth: int
) -> Declaration | None:
    if depth >= 16 or not tokens or len(tokens) > DOMAIN_LIMIT:
        return None
    term, typ = annotated(tokens)
    if typ and not placeholder(typ):
        return _ascribed(scope, env, tokens, typ, wrapper, depth)
    if (tactic := tactic_result(term)) and not tactic[0]:
        return _later(_read(scope, _fixed_inputs(env), tactic[1], wrapper, depth + 1), True)
    if part := _pair_part(term):
        return _read(scope, env, part, wrapper, depth + 1)
    if binding := local_binding(term):
        return _bound(scope, env, binding, wrapper, depth)
    if arms := list(alternatives(term)):
        return _branch_result(scope, env, arms, wrapper, depth, term[0].value == "match")
    return _call(scope, env, term, wrapper, depth)


def _branch_result(
    scope: ValueScope, env: Exports, arms: list[Arm], wrapper: str, depth: int, postponed: bool
) -> Declaration | None:
    results = (
        _read(
            scope,
            env | {canonical(t.value): Declaration(False) for t in bound_labels(arm)},
            arm.result,
            wrapper,
            depth + 1,
        )
        for arm in arms
        if not wrapper or not empty(scope, env, ungroup(arm.result), wrapper)
    )
    return _agreement(scope, results, postponed)


def _pair_part(term: list[Token]) -> list[Token]:
    if len(term) < 7 or term[0].value != "(" or term[-2].value != ".":
        return []
    index = {"1": 0, "fst": 0, "2": 1, "snd": 1}.get(term[-1].value)
    if index is None or matching_pairs(term).get(0) != len(term) - 3:
        return []
    parts = separate(term[1:-3])
    return parts[index] if len(parts) == 2 else []


def _call(
    scope: ValueScope, env: Exports, term: list[Token], wrapper: str, depth: int
) -> Declaration | None:
    if wrapper and (parts := unwrapped(scope, env, term, wrapper)):
        return _agreement(scope, (_read(scope, env, part, "", depth + 1) for part in parts))
    if (fn := invoke(scope, term)) and not fn[2]:
        return _invoke(scope, env, (fn[0], fn[1]), wrapper, depth)
    if not wrapper and (result := _grouped_method(scope, env, term, depth)):
        return result
    if not (call := application(term)):
        return None
    return _named(scope, env, call, wrapper, depth)


def _invoke(
    scope: ValueScope, env: Exports, fn_parts: tuple[Inputs, list[Token]], wrapper: str, depth: int
) -> Declaration | None:
    """Evaluate actual arguments in the caller and each binder type in the extended scope."""
    inner = dict(env)
    for name, typ, value in fn_parts[0]:
        bound = (
            explicit_alias(scope, inner, typ) if typ else _read(scope, env, value, "", depth + 1)
        )
        if bound and not typ and not bound.deferred_projection:
            bound = replace(bound, deferred_projection="parameter")
        inner[name] = bound or Declaration(False)
    return _read(scope, inner, fn_parts[1], wrapper, depth + 1)


def _named(
    scope: ValueScope, env: Exports, call: Call, wrapper: str, depth: int
) -> Declaration | None:
    fn = scope._head(call.name, env)
    if (pair := forwarded(scope, env, fn, call)) and not pair[1]:
        if (
            not wrapper
            and fn.type_arguments
            and (specified := given_type(scope, env, call, fn.type_arguments))
        ):
            return specified
        if not wrapper and (given := identity_type(scope, env, call, False)):
            return given
        return _read(scope, env, pair[0], wrapper, depth + 1)
    if wrapper:
        return _wrapped_result(scope, fn, wrapper)
    return _returned(scope, env, call)


def _wrapped_result(scope: ValueScope, fn: Declaration, wrapper: str) -> Declaration | None:
    if fn.receiver_type.removeprefix("_root_.") != wrapper:
        return None
    typ = fn.element_type
    if not typ and fn.value_shape and fn.value_shape.sequence:
        owner, field = fn.value_shape.sequence
        if owner == wrapper and isinstance(field, str):
            typ = field
    return named_result(scope, Declaration(False, receiver_type=typ), 0) if typ else None


def _grouped_method(
    scope: ValueScope, env: Exports, term: list[Token], depth: int
) -> Declaration | None:
    """A parenthesized receiver is a separate token from the following method."""
    if (
        len(term) < 5
        or term[0].value != "("
        or term[-2].value != "."
        or matching_pairs(term).get(0) != len(term) - 3
    ):
        return None
    if term[-1].kind != "ident" or not (owner := _read(scope, env, term[:-2], "", depth + 1)):
        return None
    label = canonical(term[-1].value)
    result = method_value(scope, scope._project(owner, label), Call(label, [], False))
    return _later(result, bool(owner.deferred_projection))


def _returned(scope: ValueScope, inner: Exports, call: Call) -> Declaration | None:
    fn = scope._head(call.name, inner)
    if result := dot_result(scope, inner, call, fn):
        owner = inner.get(first_component(call.name))
        return (
            _later(result, bool(owner and owner.deferred_projection))
            if result.receiver_type
            else None
        )
    if call.args:
        return _applied(scope, fn, call)
    if (
        call.name in inner
        and (fn.receiver_type or fn.deferred_projection == "constructor")
        and (fn.data_result or fn.deferred_projection)
        and not fn.arity
    ):
        return fn
    return named_result(scope, fn, 0)


def _applied(scope: ValueScope, fn: Declaration, call: Call) -> Declaration | None:
    if value := called_alias(scope, fn, call):
        return value
    if fn.arity and complete_application(fn.inputs, call.args, call.explicit):
        return named_result(scope, fn, fn.arity.total)
    return None


def _identity_mapper(scope: ValueScope, env: Exports, tokens: list[Token]) -> Declaration | None:
    term, typ = annotated(tokens)
    if not (call := application(term)) or scope.operation(call.name, env) != "id":
        return None
    if call.args:
        return identity_type(scope, env, call, True)
    args = arrow_domains(typ)
    if len(args) == 1:
        return explicit_alias(scope, env, args[0])
    return None


def _section(
    scope: ValueScope, item: Declaration | None, part: list[Token], fixed: bool
) -> Declaration | None:
    if (
        not item
        or len(part) != 3
        or part[0].value != "·"
        or part[1].value != "."
        or part[2].kind != "ident"
    ):
        return None
    label = canonical(part[2].value)
    value = method_value(scope, scope._project(item, label), Call(label, [], False))
    return _later(value, not fixed)


def _wrapped_mapper(
    scope: ValueScope, local: Exports, key: str, item: Declaration | None, wrapper: str
) -> Declaration | None:
    fn = scope._head(key, local)
    if wrapper == "Option" and standard(scope, local, key, wrapper):
        return item
    if fn.arity and fn.arity.total == 1:
        return _wrapped_result(scope, fn, wrapper)
    return None


def mapped_alias(
    scope: ValueScope, local: Exports, mapper: list[Token], source: ElementSource, wrapper: str
) -> Declaration | None:
    """Matching arrow shapes alone cannot distinguish aliases with different methods."""
    owner, fixed = source
    item = owner.components[0] if owner and owner.components else None
    term = ungroup(mapper)
    if not term:
        return item
    if len(term) == 2 and term[1].value == "·":
        term = term[:1]
    if len(term) != 1 or term[0].kind != "ident":
        if not wrapper and (
            given := _identity_mapper(scope, local, mapper) or _section(scope, item, term, fixed)
        ):
            return given
        return _body(scope, local, term, item, wrapper, fixed)
    return _named_mapper(scope, local, canonical(term[0].value), item, wrapper)


def _named_mapper(
    scope: ValueScope, local: Exports, key: str, item: Declaration | None, wrapper: str
) -> Declaration | None:
    if wrapper:
        return _wrapped_mapper(scope, local, key, item, wrapper)
    fn = scope._head(key, local)
    if scope.operation(key, local) == "id" or _forwarding(fn):
        return item
    return named_result(scope, fn, 1)


def settled(value: Declaration) -> Declaration:
    """A declaration boundary closes the inference of all method result types."""
    if value.deferred_projection:
        value = replace(value, deferred_projection=None)
    if not any(c.deferred_projection for c in value.components):
        return value
    return replace(
        value, components=tuple(replace(c, deferred_projection=None) for c in value.components)
    )


def partial_map(
    scope: ValueScope, local: Exports, call: Call, key: str, wrapper: str
) -> tuple[list[Token], Declaration | None]:
    """Fill just the missing receiver to read the other supplied slots."""
    if not (signature := layouts().get(key)):
        return [], None
    partial = call._replace(name=key)
    match = match_layout(signature, partial, [])
    if not match or match.missing or match.rest:
        return [], None
    mapper = next((a.term for a in match.values if not a.implicit and a.term), [])
    source, output = map_types(scope, local, partial, key, True)
    if not output:
        collection = Declaration(False, components=(source,)) if source else None
        output = mapped_alias(
            scope, local, mapper, ElementSource(collection, bool(source)), wrapper
        )
    return mapper, output

"""Keep the namespace of a function stored inside a homogeneous collection."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import NamedTuple

from .application_terms import Call, application, placeholder
from .case_terms import Arm, alternatives, bound_labels, separate
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical
from .input_roles import lambda_binders
from .mapped_calls import forwarded
from .mapped_wrappers import empty, standard, unwrapped
from .model import Token
from .names import Declaration, Exports
from .operand_types import layouts, match_layout
from .signature_terms import annotated, tactic_result
from .specialization import callback_parts
from .type_terms import Binding, arrow_domains, local_binding, matching_pairs, ungroup
from .typed_aliases import called_alias, dot_result, method_value
from .value_scope import ValueScope, complete_application


def named_result(scope: ValueScope, fn: Declaration, count: int) -> Declaration | None:
    """A function's own arguments must all be supplied before its result is selected."""
    if not fn.receiver_type or (fn.arity.total if fn.arity else 0) != count:
        return None
    domain = scope._head(fn.receiver_type, None).function_domain
    if not domain:
        if fn.witness or fn.predicate or fn.data_family or fn.inputs and not fn.arity:
            return None
        if not fn.receiver_type.startswith("_root_."):
            return None
        return Declaration(
            False,
            receiver_type=fn.receiver_type,
            data_result=True,
            components=fn.components,
            value_shape=fn.value_shape,
        )
    return Declaration(False, inputs=domain, receiver_type=fn.receiver_type, data_result=True)


def explicit_alias(scope: ValueScope, local: Exports, typ: list[Token]) -> Declaration | None:
    """A written function alias fixes the namespace even if the stored value used another."""
    if not typ or len(typ) > 96:
        return None
    return named_result(scope, scope.binding(ungroup(typ), local), 0)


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


def _direct(tokens: list[Token], name: str) -> bool:
    return len(tokens) == 1 and tokens[0].kind == "ident" and canonical(tokens[0].value) == name


def _later(value: Declaration | None, delayed: bool) -> Declaration | None:
    if value and value.inputs and delayed:
        return replace(value, deferred_projection="method")
    return value


def _projected(scope: ValueScope, env: Exports, body: list[Token], name: str) -> bool:
    """A method called on an inferred binder can wait until the expected type is known."""
    for _ in range(16):
        value, typ = annotated(body)
        if typ or not value:
            return False
        if (tactic := tactic_result(value)) and not tactic[0]:
            body = tactic[1]
        elif binding := local_binding(value):
            if not (step := _renamed(binding, name)):
                return False
            name, body = step
        elif nested := _forwarded_projection(scope, env, value):
            body = nested
        else:
            return _receiver(value, name)
    return False


def _renamed(binding: Binding, name: str) -> tuple[str, list[Token]] | None:
    key, head, declared, rhs, term = binding
    if not key or head or declared:
        return None
    if _direct(ungroup(term), key):
        return name, rhs
    if _direct(ungroup(rhs), name):
        return key, term
    return None


def _receiver(value: list[Token], name: str) -> bool:
    if value[0].kind == "ident":
        return canonical(value[0].value).startswith(name + ".")
    if value[0].value != "(":
        return False
    end = matching_pairs(value).get(0, len(value)) + 1
    return end < len(value) and value[end].value == "." and _direct(ungroup(value[:end]), name)


def _forwarded_projection(scope: ValueScope, env: Exports, value: list[Token]) -> list[Token]:
    if not (call := application(value)) or not call.args or identity_type(scope, env, call, False):
        return []
    pair = forwarded(scope, env, scope._head(call.name, env), call)
    return pair[0] if pair and not pair[1] else []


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
    inner = local if name == "_" else local | {name: item or Declaration(False)}
    known = fixed or bool(domain)
    if not wrapper and (forwarded_item := _constrained(scope, inner, name, body, known)):
        return forwarded_item
    value = _read(scope, inner, body, wrapper, 0)
    return _later(value, not known and _projected(scope, inner, body, name))


def _constrained(
    scope: ValueScope, env: Exports, name: str, body: list[Token], known: bool
) -> Declaration | None:
    """A concrete binder keeps its type under an ascription. A metavariable can be fixed by it."""
    term, typ = annotated(body)
    if (tactic := tactic_result(term)) and not tactic[0]:
        term, typ = annotated(tactic[1])
        known = True
    if known and _direct(term, name):
        return env.get(name)
    if typ or not term or term[0].value != "if":
        return None
    return _bound_choice(scope, env, name, term, known)


def _bound_choice(
    scope: ValueScope, env: Exports, name: str, term: list[Token], known: bool
) -> Declaration | None:
    """A concrete alternative can constrain an untyped parameter."""
    arms = list(alternatives(term))
    if len(arms) != 2:
        return None
    for i, arm in enumerate(arms):
        if _direct(ungroup(arm.result), name):
            other = ungroup(arms[1 - i].result)
            if len(other) == 1 and other[0].kind == "ident":
                if known and i == 0:
                    return env.get(name)
                return named_result(scope, scope._head(canonical(other[0].value), env), 0)
    return None


def _agreement(results: Iterator[Declaration | None]) -> Declaration | None:
    """Every nonempty branch must identify the same callable owner."""
    first = next(results, None)
    if (
        first
        and first.receiver_type
        and all(
            item and item.receiver_type == first.receiver_type and item.inputs == first.inputs
            for item in results
        )
    ):
        return first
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
    value = explicit_alias(scope, env, domain) if domain else _read(scope, env, rhs, "", depth + 1)
    return _read(scope, env | {name: value or Declaration(False)}, body, wrapper, depth + 1)


def _read(
    scope: ValueScope, env: Exports, tokens: list[Token], wrapper: str, depth: int
) -> Declaration | None:
    if depth >= 16 or not tokens or len(tokens) > DOMAIN_LIMIT:
        return None
    term, typ = annotated(tokens)
    if typ and not placeholder(typ):
        return _written(scope, env, typ, wrapper)
    if (tactic := tactic_result(term)) and not tactic[0]:
        return _read(scope, env, tactic[1], wrapper, depth + 1)
    if part := _pair_part(term):
        return _read(scope, env, part, wrapper, depth + 1)
    if binding := local_binding(term):
        return _bound(scope, env, binding, wrapper, depth)
    if arms := list(alternatives(term)):
        return _branch_result(scope, env, arms, wrapper, depth)
    return _call(scope, env, term, wrapper, depth)


def _branch_result(
    scope: ValueScope, env: Exports, arms: list[Arm], wrapper: str, depth: int
) -> Declaration | None:
    return _agreement(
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
        return _agreement(_read(scope, env, part, "", depth + 1) for part in parts)
    if not wrapper and (result := _grouped_method(scope, env, term, depth)):
        return result
    if not (call := application(term)):
        return None
    fn = scope._head(call.name, env)
    if (pair := forwarded(scope, env, fn, call)) and not pair[1]:
        if not wrapper and (given := identity_type(scope, env, call, False)):
            return given
        return _read(scope, env, pair[0], wrapper, depth + 1)
    if wrapper:
        return _wrapped_result(scope, fn, wrapper)
    return _returned(scope, env, call)


def _wrapped_result(scope: ValueScope, fn: Declaration, wrapper: str) -> Declaration | None:
    if fn.receiver_type.removeprefix("_root_.") == wrapper and fn.element_type:
        return named_result(scope, Declaration(False, receiver_type=fn.element_type), 0)
    return None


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
    return method_value(scope, scope._project(owner, label), Call(label, [], False))


def _returned(scope: ValueScope, inner: Exports, call: Call) -> Declaration | None:
    fn = scope._head(call.name, inner)
    if result := dot_result(scope, inner, call, fn):
        return result if result.receiver_type else None
    if call.args:
        if value := called_alias(scope, fn, call):
            return value
        if fn.arity and complete_application(fn.inputs, call.args, call.explicit):
            return named_result(scope, fn, fn.arity.total)
        return None
    if call.name in inner and fn.receiver_type and fn.data_result and not fn.arity:
        return fn
    return named_result(scope, fn, 0)


def identity_type(scope: ValueScope, env: Exports, call: Call, partial: bool) -> Declaration | None:
    """An explicit type parameter on id supplies its result, even with a reducible alias."""
    if not call.args or scope.operation(call.name, env) != "id":
        return None
    signature = layouts()["id"]
    matched = match_layout(signature, call, None)
    if not matched or matched.rest or matched.missing != ([1] if partial else []):
        return None
    return explicit_alias(scope, env, matched.result_type(signature))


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
    if (
        fn.receiver_type.removeprefix("_root_.") == wrapper
        and fn.element_type
        and fn.arity
        and fn.arity.total == 1
    ):
        return named_result(scope, Declaration(False, receiver_type=fn.element_type), 0)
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

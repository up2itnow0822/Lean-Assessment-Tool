"""Keep the namespace of a function stored inside a homogeneous collection."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import Call, application, placeholder
from .case_terms import alternatives, bound_labels
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical
from .input_roles import lambda_binders
from .mapped_calls import forwarded
from .mapped_wrappers import empty, unwrapped
from .model import Token
from .names import Declaration, Exports
from .operand_types import layouts, match_layout
from .signature_terms import annotated
from .specialization import lambda_parts
from .type_terms import Binding, local_binding, ungroup
from .typed_aliases import called_alias, dot_result
from .value_scope import ValueScope


def named_result(scope: ValueScope, fn: Declaration, count: int) -> Declaration | None:
    """A function's own arguments must all be supplied before its result is selected."""
    if not fn.receiver_type or (fn.arity.total if fn.arity else 0) != count:
        return None
    domain = scope._head(fn.receiver_type, None).function_domain
    if not domain:
        return None
    return Declaration(False, inputs=domain, receiver_type=fn.receiver_type, data_result=True)


def explicit_alias(scope: ValueScope, local: Exports, typ: list[Token]) -> Declaration | None:
    """A written function alias fixes the namespace even if the stored value used another."""
    if not typ or len(typ) > 96:
        return None
    return named_result(scope, scope.binding(ungroup(typ), local), 0)


def map_result(
    scope: ValueScope, local: Exports, call: Call, key: str, dot: bool
) -> Declaration | None:
    """Apply a written map result parameter before looking at the body of its callback."""
    if not key or not (signature := layouts().get(key)):
        return None
    match = match_layout(signature, call._replace(name=key), [] if dot else None)
    if not match or match.missing or match.rest:
        return None
    return explicit_alias(scope, local, match.result_type(signature))


def _forwarding(fn: Declaration) -> bool:
    """The only explicit input has exactly the polymorphic result type."""
    sig = fn.type_arguments
    if not sig or not sig.direct_result:
        return False
    items = [p for p in sig.slots if not p.implicit]
    return len(items) == 1 and not items[0].nested and items[0].variable == sig.direct_result


def _body(
    scope: ValueScope, local: Exports, part: list[Token], item: Declaration | None, wrapper: str
) -> Declaration | None:
    if not (parts := lambda_parts(part)):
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
    return _read(scope, inner, body, wrapper, 0)


def _agreement(results: Iterator[Declaration | None]) -> Declaration | None:
    """Every nonempty branch must identify the same callable owner."""
    first = next(results, None)
    if (
        first
        and first.receiver_type
        and first.inputs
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
    if binding := local_binding(term):
        return _bound(scope, env, binding, wrapper, depth)
    if arms := list(alternatives(term)):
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
    return _call(scope, env, term, wrapper, depth)


def _call(
    scope: ValueScope, env: Exports, term: list[Token], wrapper: str, depth: int
) -> Declaration | None:
    if wrapper and (parts := unwrapped(scope, env, term, wrapper)):
        return _agreement(_read(scope, env, part, "", depth + 1) for part in parts)
    if not (call := application(term)):
        return None
    fn = scope._head(call.name, env)
    if call.args and (pair := forwarded(scope, env, fn, call)) and not pair[1]:
        return _read(scope, env, pair[0], wrapper, depth + 1)
    if wrapper:
        if fn.receiver_type.removeprefix("_root_.") == wrapper and fn.element_type:
            return named_result(scope, Declaration(False, receiver_type=fn.element_type), 0)
        return None
    return _returned(scope, env, call)


def _returned(scope: ValueScope, inner: Exports, call: Call) -> Declaration | None:
    fn = scope._head(call.name, inner)
    if result := dot_result(scope, inner, call, fn):
        return result if result.inputs and result.receiver_type else None
    if call.args:
        return called_alias(scope, fn, call)
    if call.name in inner and fn.receiver_type and fn.data_result and not fn.arity:
        return fn
    return named_result(scope, fn, 0)


def mapped_alias(
    scope: ValueScope, local: Exports, mapper: list[Token], owner: Declaration | None, wrapper: str
) -> Declaration | None:
    """Matching arrow shapes alone cannot distinguish aliases with different methods."""
    item = owner.components[0] if owner and owner.components else None
    term = ungroup(mapper)
    if not term:
        return item
    if len(term) != 1 or term[0].kind != "ident":
        return _body(scope, local, term, item, wrapper)
    if wrapper:
        return None
    key = canonical(term[0].value)
    fn = scope._head(key, local)
    if scope.operation(key, local) == "id" or _forwarding(fn):
        return item
    return named_result(scope, fn, 1)

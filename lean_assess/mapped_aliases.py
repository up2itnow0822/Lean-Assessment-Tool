"""Keep the namespace of a function stored inside a homogeneous collection."""

from __future__ import annotations

from .application_terms import Call, application
from .identifiers import canonical
from .input_roles import lambda_binders
from .model import Token
from .names import Declaration, Exports
from .specialization import lambda_parts
from .type_terms import ungroup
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


def _forwarding(fn: Declaration) -> bool:
    """The only explicit input has exactly the polymorphic result type."""
    sig = fn.type_arguments
    if not sig or not sig.direct_result:
        return False
    items = [p for p in sig.slots if not p.implicit]
    return len(items) == 1 and not items[0].nested and items[0].variable == sig.direct_result


def _body(
    scope: ValueScope, local: Exports, part: list[Token], item: Declaration | None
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
    if not (call := application(ungroup(body))):
        return None
    if call.name == name and not call.args:
        return item
    return _returned(scope, inner, call)


def _returned(scope: ValueScope, inner: Exports, call: Call) -> Declaration | None:
    fn = scope._head(call.name, inner)
    if result := dot_result(scope, inner, call, fn):
        return result if result.inputs and result.receiver_type else None
    if call.args:
        return called_alias(scope, fn, call)
    return named_result(scope, fn, 0)


def mapped_alias(
    scope: ValueScope, local: Exports, mapper: list[Token], owner: Declaration | None
) -> Declaration | None:
    """Matching arrow shapes alone cannot distinguish aliases with different methods."""
    item = owner.components[0] if owner and owner.components else None
    term = ungroup(mapper)
    if not term:
        return item
    if len(term) != 1 or term[0].kind != "ident":
        return _body(scope, local, term, item)
    key = canonical(term[0].value)
    fn = scope._head(key, local)
    if scope.operation(key, local) == "id" or _forwarding(fn):
        return item
    return named_result(scope, fn, 1)

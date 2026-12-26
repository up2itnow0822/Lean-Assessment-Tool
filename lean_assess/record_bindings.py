"""Match a record initializer to the type at a direct use of its binder."""

from __future__ import annotations

from .application_terms import Call, application, placeholder
from .constructor_types import input_shape
from .identifiers import canonical
from .model import Token
from .names import Declaration, Exports, Parameter, Shape
from .operand_types import layouts, match_layout
from .prop_types import PropNames
from .type_terms import local_binding, ungroup


def named(term: list[Token], key: str) -> bool:
    return bool(
        key
        and key != "_"
        and len(term) == 1
        and term[0].kind == "ident"
        and canonical(term[0].value) == canonical(key)
    )


def unary_input(scope: PropNames, env: Exports, name: str) -> Shape | None:
    """A unary conversion can have different input and output field orders."""
    inputs = env[name].inputs if name in env else scope.call(name, env)
    ordinary = [p for p in inputs if not p.implicit]
    if len(ordinary) == 1 and ordinary[0].proof is False and not ordinary[0].defaulted:
        return ordinary[0].shape
    return None


def _identity(
    scope: PropNames, env: Exports, call: Call
) -> tuple[list[Token], Shape | None] | None:
    """An explicit type on id fixes its input before any later coercion."""
    signature = layouts()["id"]
    args = match_layout(signature, call, None)
    if not args or args.rest or args.missing:
        return None
    typ = args.result_type(signature)
    value = args.values[-1].term
    if not typ or placeholder(typ):
        return value, None
    layout = input_shape(scope, typ, env)
    return (value, layout) if layout else None


def _operand(
    scope: PropNames, env: Exports, term: list[Token]
) -> tuple[list[Token], Shape | None] | None:
    if not (call := application(term)) or not call.args:
        return None
    if scope.operation(call.name, env) == "id":
        return _identity(scope, env, call)
    if not call.explicit and len(call.args) == 1 and (shape := unary_input(scope, env, call.name)):
        return call.args[0], shape
    return None


def _function(scope: PropNames, env: Exports, rhs: list[Token]) -> Declaration:
    """A local name can denote a conversion or an identity specialized to one type."""
    term = ungroup(rhs)
    if len(term) == 1 and term[0].kind == "ident":
        key = canonical(term[0].value)
        if scope.operation(key, env) == "id":
            return Declaration(False, operation="id")
        return scope._head(key, env)
    if (call := application(term)) and scope.operation(call.name, env) == "id":
        signature = layouts()["id"]
        args = match_layout(signature, call, None)
        if args and not args.rest and args.missing == [1]:
            shape = input_shape(scope, args.result_type(signature), env)
            return Declaration(False, inputs=(Parameter("a", False, shape=shape),))
    return Declaration(False)


Initializer = tuple[str, list[Token], Exports]


def _saved(term: list[Token], stack: list[Initializer]) -> tuple[list[Token], Exports] | None:
    """Return to the initializer's own environment, before the name was introduced."""
    while stack:
        name, rhs, outer = stack.pop()
        if named(term, name):
            return rhs, outer
    return None


def binding_source(
    scope: PropNames, env: Exports, key: str, body: list[Token]
) -> tuple[list[Token], Shape | None]:
    """Stop at the first unknown call. A nearer typed input replaces the outer layout."""
    key = canonical(key)
    binder = Declaration(False)
    local = env | {key: binder}
    stack: list[Initializer] = []
    term = ungroup(body)
    layout = None
    for _ in range(12):
        if len(term) < 2:
            if not (saved := _saved(term, stack)):
                break
            value, local = saved
        elif binding := local_binding(term):
            name, head, typ, rhs, value = binding
            if not name or head or typ:
                break
            stack.append((name, rhs, local))
            local = local | {name: _function(scope, local, rhs)}
        elif item := _operand(scope, local, term):
            value, written = item
            layout = written or layout
        else:
            break
        term = ungroup(value)
    return (term, layout) if local[key] is binder else ([], None)

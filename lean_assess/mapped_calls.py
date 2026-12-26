"""Read the callable part of a mapped value after supplying its arguments."""

from __future__ import annotations

from .application_terms import Call
from .call_values import Value, choice, remaining
from .identifiers import canonical
from .input_roles import function_inputs
from .model import Token
from .names import Declaration, Exports, Parameters, Signature
from .type_arguments import partition_arguments, result_operands, signature_of
from .type_terms import arrow_domains, codomain
from .value_scope import ValueScope


def declared_inputs(scope: ValueScope, local: Exports, typ: list[Token]) -> Parameters:
    """For a signature such as Rate → Quote, include Quote's own inputs."""
    slots, names = function_inputs(scope, typ, local)
    if slots and arrow_domains(typ):
        target = codomain(typ)
        if len(target) == 1:
            slots += scope._head(canonical(target[0]), names).function_domain
    return slots


def apply_inputs(slots: Parameters, call: Call) -> Parameters:
    """Bind written arguments first. Only the remaining defaults can be filled."""
    if not slots:
        return ()
    residual = remaining(Signature(slots), call.args, call.explicit).signature
    if not residual:
        return ()
    if call.explicit:
        return residual.inputs
    return tuple(p for p in residual.inputs if not p.implicit)


def identity_value(
    scope: ValueScope, local: Exports, call: Call
) -> tuple[list[Token], list[list[Token]]] | None:
    if call.name not in {"id", "_root_.id"} or scope.operation(call.name, local) != "id":
        return None
    named, args = partition_arguments(call.args)
    if call.explicit and "α" not in named:
        next(args, None)
    named.pop("α", None)
    value = named.pop("a", None) or next(args, [])
    return (value, list(args)) if value and not named else None


def returned_argument(
    scope: ValueScope, local: Exports, decl: Declaration, call: Call
) -> list[Token]:
    """A complete polymorphic call can return its argument's type."""
    if not call.args:
        return []
    if call.name in {"id", "_root_.id"} and scope.operation(call.name, local) != "id":
        return []
    signature = decl.type_arguments if call.name in local else signature_of(call.name, decl)
    if signature and signature.direct_result:
        values = list(result_operands(signature, call.args, call.explicit))
        if len(values) == 1:
            return values[0]
    return []


def common_inputs(possible: list[Parameters]) -> Parameters:
    """Different branches may use different names for the same positions."""
    if not possible or not all(possible):
        return ()
    result = choice([Value(Signature(slots)) for slots in possible]).signature
    return result.inputs if result else ()

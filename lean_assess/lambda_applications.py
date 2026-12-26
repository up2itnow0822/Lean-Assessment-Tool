"""Keep the argument of a piped lambda intact and trace its result constraints."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Inputs, application, lambda_call, outer_pipes, placeholder
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical
from .input_roles import explicit_inputs, lambda_binders
from .mapped_wrappers import available
from .model import Token
from .names import Declaration, Exports
from .operand_types import Application, Pattern, layouts, match_layout
from .sequence_literals import index_at
from .specialization import arity, callback_parts
from .type_terms import matching_pairs, ungroup
from .value_scope import ValueScope


def _piped(scope: ValueScope, term: list[Token]) -> tuple[Inputs, list[Token]] | None:
    """In xs |> (fun ys => body), the entire left side binds to ys."""
    if not any(t.value in {"|>", "<|", "$"} for t in term) or scope.notation.defines("|"):
        return None
    right, left = outer_pipes(term, matching_pairs(term))
    if 0 < right < len(term) - 1 and left == len(term):
        callback, arg = term[right + 1 :], term[:right]
    elif right < 0 and 0 < left < len(term) - 1:
        callback, arg = term[:left], term[left + 1 :]
    else:
        return None
    parts = callback_parts(ungroup(callback))
    if not parts or len(fields := lambda_binders(parts[0])) != 1:
        return None
    name, typ = fields[0]
    return [(name, typ, arg)], parts[1]


def invoke(
    scope: ValueScope, term: list[Token]
) -> tuple[Inputs, list[Token], list[list[Token]]] | None:
    """Read grouped and piped applications with the same input and result rules."""
    if not term or len(term) > DOMAIN_LIMIT or not any(t.value in {"fun", "λ"} for t in term):
        return None
    if piped := _piped(scope, term):
        return *piped, []
    if term[0].value == "(":
        return lambda_call(term, scope.notation.argument)
    return None


def _index_default(name: str, term: list[Token]) -> bool:
    """Match xs[i]?.getD d and (xs[i]?).getD d with a real fallback."""
    pairs = matching_pairs(term)
    end = pairs.get(0, pairs.get(1, len(term)) + 1)
    if end + 3 >= len(term) or [t.value for t in term[end + 1 : end + 3]] != [".", "getD"]:
        return False
    index = ungroup(term[: end + 1])
    if not index or canonical(index[0].value) != name:
        return False
    pairs = matching_pairs(index)
    return index_at(index, pairs, 1) and pairs[1] + 2 == len(index) and index[-1].value == "?"


def _same_element(args: Application, target: int, name: str) -> bool:
    receiver = any(
        isinstance(arg.typ, Pattern)
        and arg.typ.args == (target,)
        and len(arg.term) == 1
        and canonical(arg.term[0].value) == name
        for arg in args.values
    )
    return receiver and any(not a.implicit and a.typ == target for a in args.values)


def _prefix_default(scope: ValueScope, env: Exports, name: str, term: list[Token]) -> bool:
    """A known prefix getter can constrain an untyped xs before the caller supplies it."""
    if not (call := application(term)):
        return False
    key = call.name.removeprefix("_root_.")
    if not (signature := layouts().get(key)) or not isinstance(signature.result, int):
        return False
    if not available(scope, env, call.name):
        return False
    args = match_layout(signature, call, None)
    if not args or args.missing or args.rest or args.result_type(signature):
        return False
    return _same_element(args, signature.result, name)


def defaults_first(scope: ValueScope, env: Exports, inputs: Inputs, body: list[Token]) -> bool:
    """An unresolved dot, unlike List.headD, waits for an input type."""
    if len(inputs) != 1:
        return False
    name, typ, _ = inputs[0]
    if typ and not placeholder(typ):
        return False
    term = ungroup(body)
    return _index_default(name, term) or _prefix_default(scope, env, name, term)


def inferred_input(value: Declaration) -> Declaration:
    if not value.components or value.receiver_type.removeprefix("_root_.") not in {
        "List",
        "Array",
        "Vector",
        "Option",
    }:
        return value
    return replace(
        value, components=(replace(value.components[0], deferred_projection="parameter"),)
    )


def pending_result(scope: ValueScope, entry: Declaration) -> bool:
    if not entry.arity or not entry.arity.total or not entry.data_result or not entry.receiver_type:
        return False
    if entry.witness or entry.predicate or entry.data_family:
        return False
    owner = scope._head(entry.receiver_type, None)
    if not owner.function_domain and not owner.data_family:
        return False
    return (
        len(entry.inputs) >= entry.arity.total
        and entry.inputs[entry.arity.total :] == owner.function_domain
    )


def resolved_value(scope: ValueScope, entry: Declaration) -> bool:
    """Only retain an actual value with no parameters left ahead of its result."""
    if not entry.receiver_type:
        return False
    if entry.witness or entry.predicate or entry.data_family:
        return False
    nominal = scope._head(entry.receiver_type, None)
    if entry.inputs:
        return nominal.function_domain == entry.inputs
    return entry.data_result or nominal.data_family


def lambda_result(
    scope: ValueScope,
    env: Exports,
    term: list[Token],
    decl: Declaration,
    read: Callable[[Exports, list[Token]], Declaration],
) -> Declaration | None:
    """A typed lambda can return a function with a different method namespace."""
    if not 1 <= len(term) <= 96 or term[0].value not in {"fun", "λ", "("}:
        return None
    if not (parts := callback_parts(ungroup(term))):
        return None
    head, body = parts
    if not (context := explicit_inputs(scope, head, env)):
        return None
    slots, local = context
    result = read(local, body)
    if not slots:
        return None
    bound = arity(head, [])
    if result.arity and pending_result(scope, result):
        bound = bound.followed_by(result.arity)
        slots += result.inputs[: result.arity.total]
    elif not resolved_value(scope, result):
        return None
    return replace(
        decl,
        receiver_type=result.receiver_type,
        arity=bound,
        inputs=slots,
        data_result=True,
        components=result.components,
        value_shape=result.value_shape,
    )

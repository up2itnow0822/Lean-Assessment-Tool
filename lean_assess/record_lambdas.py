"""Track record slots of a local function across partial and piped calls."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import replace
from typing import NamedTuple

from .application_terms import Call, actuals, atomic_arguments, placeholder, spine
from .case_terms import separate
from .case_values import declared, subject
from .choice_values import common
from .constructor_types import input_shape
from .identifiers import canonical, first_component
from .input_roles import lambda_binders
from .lambda_applications import pending_result
from .mapped_calls import apply_inputs, common_inputs
from .mapped_wrappers import unwrapped
from .model import Token
from .names import Arity, Declaration, Exports, Parameter, Parameters, Shape
from .prop_types import PropNames
from .record_calls import Input
from .specialization import callback_parts
from .type_arguments import matched_operands
from .type_terms import ungroup
from .value_scope import literal_receiver

FormalLayouts = Callable[[Exports, list[Token]], dict[str, Shape]]


def _member(values: list[Declaration]) -> Declaration:
    """The element type may agree even when two lambdas name their parameters differently."""
    member = common(values)
    if member.inputs or not (slots := common_inputs([v.inputs for v in values])):
        return member
    arities = {v.arity for v in values}
    return replace(member, inputs=slots, arity=arities.pop() if len(arities) == 1 else None)


def stored_functions(
    scope: PropNames, env: Exports, term: list[Token], resolve: Callable[[list[Token]], Declaration]
) -> Declaration | None:
    """Tuples keep each function's inputs. A sequence needs one shared signature."""
    if len(term) > 192 or not any(t.value in {"fun", "λ"} for t in term):
        return None
    if literal := literal_receiver(scope, term):
        owner = literal.receiver_type.removeprefix("_root_.")
        items = unwrapped(scope, env, term, owner)
        member = _member([resolve(part) for part in items])
        return replace(literal, data_result=True, components=(member,))
    parts = separate(term)
    if len(parts) < 2:
        return None
    value = subject(scope, env, term)
    if value.receiver_type.removeprefix("_root_.") != "Prod" or len(parts) != len(value.components):
        return None
    fields = tuple(
        resolve(part) if any(t.value in {"fun", "λ"} for t in part) else field
        for part, field in zip(parts, value.components, strict=True)
    )
    return replace(value, components=fields)


class RecordLambda(NamedTuple):
    slots: Parameters
    args: list[list[Token]]
    body: list[Token]
    pending: Declaration | None

    def supplied(self, result: Shape | None = None) -> Iterator[Input]:
        for param, arg in matched_operands(self.slots, self.args, False):
            if param.shape:
                yield arg, param.shape
        if result and not self.pending and self.body:
            yield self.body, result


def _pending(scope: PropNames, local: Exports, body: list[Token]) -> Parameters:
    """A function returning xs.getD i still needs a fallback."""
    returned = subject(scope, local, body)
    if returned.arity and pending_result(scope, returned):
        return returned.inputs[: returned.arity.total]
    return ()


def _signature(
    scope: PropNames,
    env: Exports,
    params: list[tuple[str, list[Token]]],
    body: list[Token],
    infer: FormalLayouts,
    helper: bool,
) -> Parameters:
    """An unannotated parameter can borrow the type of a direct use in the body."""
    local = dict(env)
    fixed: dict[str, Shape | None] = {}
    for key, typ in params:
        key = canonical(key)
        if typ and not placeholder(typ):
            fixed[key] = input_shape(scope, typ, local)
            local[key] = declared(scope, typ, local)
        else:
            local[key] = Declaration(False)
    pending = _pending(scope, local, body)
    if not helper and len(params) == 1 and not pending:
        # Unary callbacks have a separate identity and coercion path.
        return ()
    inferred = infer(local, body) if len(fixed) < len(params) else {}
    slots = []
    for name, _ in params:
        label = canonical(name)
        layout = fixed.get(label, inferred.get(label))
        slots.append(Parameter(label, False if layout else None, shape=layout))
    return tuple(slots) + pending


def _parts(term: list[Token]) -> tuple[list[Token], list[list[Token]]] | None:
    """Use the original group boundaries, including the last argument of a pipe."""
    term = ungroup(term)
    if not term or len(term) > 192 or not any(t.value in {"fun", "λ"} for t in term):
        return None
    if len(separate(term)) != 1:
        return None
    if term[0].value in {"fun", "λ"}:
        return term, []
    groups = spine(term)
    if not groups or not atomic_arguments(groups[1:]):
        return None
    return ungroup(groups[0]), groups[1:]


def _parameters(
    term: list[Token], header: list[Token] | None
) -> tuple[list[tuple[str, list[Token]]], list[Token]]:
    """Successive anonymous functions introduce arguments in application order."""
    params = lambda_binders(header) if header else []
    if header and not params:
        return [], []
    while parts := callback_parts(term):
        if not (group := lambda_binders(parts[0])):
            return [], []
        params.extend(group)
        term = parts[1]
    return params, term


def returned_body(source: list[Token], header: list[Token], call: Call) -> list[Token]:
    """Only the complete call has the type of the final body."""
    if not atomic_arguments(call.args):
        return []
    params, body = _parameters(ungroup(source), header)
    if not params or len(params) != len(call.args):
        return []
    names = [canonical(key) for key, _ in params]
    if len(list(actuals(names, call.args))) != len(params):
        return []
    return body


def referenced(term: list[Token]) -> set[str]:
    """Include a selector's receiver in the names that an expression depends on."""
    return {first_component(canonical(t.value)) for t in term if t.kind == "ident"}


def caller_inputs(
    env: Exports, hidden: set[str], source: list[Token], term: list[Token], pos: int
) -> tuple[Exports, list[Token]] | None:
    """Keep a caller's later y separate from the y captured by an earlier y.getD."""
    args = term[:pos] + term[pos + 1 :]
    bound = {k: env[k] for k in hidden & referenced(args) & env.keys()}
    conflicts = bound.keys() & referenced(source)
    if not conflicts:
        return bound, term
    if any(t.value in {"fun", "λ", "let", "have", "match", "by", ":="} for t in args):
        return None
    used = referenced(source) | referenced(term) | env.keys()
    renamed = list(term)
    for name in sorted(conflicts):
        fresh = name + "'"
        while fresh in used:
            fresh += "'"
        used.add(fresh)
        bound[fresh] = bound.pop(name)
        for i, token in enumerate(term):
            if i == pos or token.kind != "ident":
                continue
            value = canonical(token.value)
            if first_component(value) == name:
                renamed[i] = replace(token, value=fresh + value[len(name) :])
    return bound, renamed


def _returned(body: list[Token], extra: list[list[Token]]) -> list[Token]:
    """Apply trailing operands to a directly returned function."""
    if not extra:
        return body
    if not body or body[0].kind != "ident" or not atomic_arguments(extra):
        return []
    return body + [token for arg in extra for token in arg]


def applied_body(
    scope: PropNames,
    env: Exports,
    source: list[Token],
    args: list[list[Token]],
    caller: Exports,
    header: list[Token],
) -> tuple[Exports, list[Token]] | None:
    """A supplied argument may type a value captured outside the lambda."""
    params, body = _parameters(source, header)
    body = _returned(body, args[len(params) :])
    if not params or not body:
        return None
    names = [canonical(name) for name, _ in params]
    if not (env.keys() - set(names)) & referenced(body):
        return None
    matched = list(actuals(names, args[: len(params)]))
    if len(matched) != len(names) or len(set(names)) != len(names):
        return None
    local: Exports = {}
    for (key, typ), (name, arg) in zip(params, matched, strict=True):
        if not name or name != canonical(key):
            return None
        if typ and not placeholder(typ):
            local[name] = declared(scope, typ, env | local)
        else:
            local[name] = subject(scope, caller, arg)
    return local, body


def _applied(slots: Parameters, args: list[list[Token]], body: list[Token]) -> RecordLambda | None:
    rest = apply_inputs(slots, Call("", args, False)) if args else slots
    if len(rest) + len(args) != len(slots):
        return None
    fn = None
    if rest:
        fn = Declaration(False, inputs=rest, data_result=True, arity=Arity(len(rest), len(rest)))
    return RecordLambda(slots, args, body, fn)


def read_lambda(
    scope: PropNames,
    env: Exports,
    term: list[Token],
    infer: FormalLayouts,
    header: list[Token] | None,
) -> RecordLambda | None:
    """Preserve the supplied and pending record slots of a local helper."""
    applied = (term, []) if header else _parts(term)
    if not applied:
        return None
    params, body = _parameters(applied[0], header)
    args = applied[1]
    if not params:
        return None
    names = [canonical(name) for name, _ in params if name != "_"]
    if len(set(names)) != len(names):
        return None
    slots = _signature(scope, env, params, body, infer, bool(header))
    if not any(slot.shape for slot in slots):
        return None
    return _applied(slots, args, body if len(slots) == len(params) else [])

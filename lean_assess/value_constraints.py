"""Resolve nominal function aliases where Lean may constrain an expected type."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, application, outer_pipes, placeholder
from .case_terms import separate
from .lambda_applications import defaults_first, invoke
from .model import Token
from .names import Declaration, Exports, TypeArguments, member_owners
from .operand_types import layouts, match_layout
from .sequence_literals import receiver_end
from .type_arguments import matched_operands
from .type_ascriptions import ascribed_domain
from .type_terms import local_binding, matching_pairs, ungroup
from .value_scope import ValueScope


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


def identity_type(scope: ValueScope, env: Exports, call: Call, partial: bool) -> Declaration | None:
    """An explicit type parameter on id supplies its result, even with a reducible alias."""
    if not call.args or scope.operation(call.name, env) != "id":
        return None
    signature = layouts()["id"]
    matched = match_layout(signature, call, None)
    if not matched or matched.rest or matched.missing != ([1] if partial else []):
        return None
    return explicit_alias(scope, env, matched.result_type(signature))


def given_type(
    scope: ValueScope, env: Exports, call: Call, sig: TypeArguments
) -> Declaration | None:
    """A supplied type argument fixes the result of a polymorphic identity."""
    for slot, term in matched_operands(sig.slots, call.args, call.explicit):
        if slot.name == sig.direct_result and not placeholder(term):
            return explicit_alias(scope, env, term)
    return None


def _fixed(scope: ValueScope, env: Exports, term: list[Token]) -> bool:
    """A receiver is elaborated first. A polymorphic prefix call can inherit its result."""
    if term[0].value in {"if", "match", "by", "fun", "λ", "do"}:
        return False
    if len(term) == 1:
        return True
    if len(separate(term)) > 1:
        # A tuple literal can receive an expected type for each component.
        return False
    if term[0].value == "let":
        return _let_result(scope, env, term)
    if fn := invoke(scope, term):
        params, body, rest = fn
        return not rest and (
            defaults_first(scope, env, params, body)
            or all(typ and not placeholder(typ) for _, typ, _ in params)
        )
    if _previous_argument(term):
        return True
    if not (call := application(term)):
        return True
    return _fixed_call(scope, env, call)


def _previous_argument(term: list[Token]) -> bool:
    """Only a supplied receiver or a completed inner application constrains a later call."""
    pairs = matching_pairs(term)
    if any(t.value == "|>" for t in term):
        before, after = outer_pipes(term, pairs)
        if before > 0:
            if after < len(term):
                return True
            term = term[before + 1 :]
            head = ungroup(term)
            if not head or head[0].value in {"fun", "λ"}:
                return False
            pairs = matching_pairs(term)
    return _has_receiver(term, pairs)


def _has_receiver(term: list[Token], pairs: dict[int, int]) -> bool:
    """Grouped calls and receiver syntax can fix an argument before an outer application."""
    end = receiver_end(term, pairs)
    if end > 1 and (end == len(term) or term[end].value == "."):
        return True
    if term[0].value != "(" or 0 not in pairs or term[1].value in {"fun", "λ"}:
        return False
    inner = application(term[1 : pairs[0]])
    return bool(inner and inner.args)


def _let_result(scope: ValueScope, env: Exports, term: list[Token]) -> bool:
    """The final expression in a local block inherits its expected type."""
    for _ in range(16):
        binding = local_binding(term)
        if not binding:
            return True
        body = binding[-1]
        if ascribed_domain(body):
            return True
        term = ungroup(body)
        if not term or term[0].value != "let":
            return bool(term and _fixed(scope, env, term))
    return False


def _fixed_call(scope: ValueScope, env: Exports, call: Call) -> bool:
    if scope.operation(call.name, env) == "id":
        return identity_type(scope, env, call, False) is not None
    decl = scope._head(call.name, env)
    if decl.type_arguments and decl.type_arguments.direct_result:
        return given_type(scope, env, call, decl.type_arguments) is not None
    return _typed_result(call)


def _typed_result(call: Call) -> bool:
    """A prefix getter may specify its element type by name or under `@`."""
    signature = layouts().get(call.name.removeprefix("_root_."))
    if not signature:
        return True
    args = match_layout(signature, call, None)
    if not args or args.missing:
        return False
    typ = args.result_type(signature)
    return bool(typ and not placeholder(typ))


def related(scope: ValueScope, actual: str, written: str) -> bool:
    """Only follow declared abbreviations. A coercion to a different type can change the result."""
    if not actual or not written or actual == written:
        return False
    left = set(member_owners(scope._find, actual))
    return not left.isdisjoint(member_owners(scope._find, written))


def _matching_items(scope: ValueScope, field: Declaration, target: Declaration) -> bool:
    if field.inputs:
        return field.inputs == target.inputs
    return related(scope, field.receiver_type, target.receiver_type)


def product_type(scope: ValueScope, value: Declaration) -> bool:
    """A declared abbreviation can carry both product fields under its own name."""
    return len(value.components) == 2 and any(
        owner.removeprefix("_root_.") == "Prod"
        for owner in member_owners(scope._find, value.receiver_type)
    )


def _matching_product(scope: ValueScope, actual: Declaration, written: Declaration) -> bool:
    """A check on a known pair preserves both fields when all the leaf types agree."""
    pending = [(actual, written)]
    for _ in range(96):
        if not pending:
            return True
        left, right = pending.pop()
        if not left.receiver_type or left.inputs != right.inputs or left.deferred_projection:
            return False
        if not _matching_owner(scope, left, right):
            return False
        if len(left.components) != len(right.components):
            return False
        pending.extend(zip(left.components, right.components, strict=True))
    return False


def _matching_owner(scope: ValueScope, left: Declaration, right: Declaration) -> bool:
    """Function abbreviations can have different names and the same arrow type."""
    if left.receiver_type.removeprefix("_root_.") == right.receiver_type.removeprefix("_root_."):
        return True
    if left.inputs and right.receiver_type:
        a = scope._head(left.receiver_type, None)
        b = scope._head(right.receiver_type, None)
        return bool(
            a.function_domain == b.function_domain == left.inputs
            and a.function_result
            and a.function_result == b.function_result
        )
    return related(scope, left.receiver_type, right.receiver_type)


def _compatible(scope: ValueScope, actual: Declaration, written: Declaration) -> bool:
    if not actual.receiver_type or actual.arity and actual.arity.total or actual.witness:
        return False
    if actual.components and written.components:
        if product_type(scope, written):
            return _matching_product(scope, actual, written)
        if actual.receiver_type == written.receiver_type:
            return _matching_items(scope, actual.components[0], written.components[0])
    if actual.deferred_projection or actual.inputs != written.inputs:
        return False
    return bool(actual.inputs) or related(scope, actual.receiver_type, written.receiver_type)


def ascribed(
    scope: ValueScope,
    env: Exports,
    tokens: list[Token],
    written: Declaration,
    resolve: Callable[[list[Token]], Declaration],
) -> Declaration:
    """`show` fixes the type. An ascription can also fill an unsolved result parameter."""
    if not written.receiver_type or written.witness or written.predicate:
        return written
    typ = ascribed_domain(tokens)
    if not typ:
        return written
    term = ungroup(tokens)[: -len(typ) - 1]
    return checked_value(scope, env, term, written, resolve)


def checked_value(
    scope: ValueScope,
    env: Exports,
    term: list[Token],
    written: Declaration,
    resolve: Callable[[list[Token]], Declaration],
) -> Declaration:
    """A pattern annotation checks its initializer before destructuring the value."""
    inner = ungroup(term)
    if not inner or not (ascribed_domain(term) or _fixed(scope, env, inner)):
        return written
    actual = resolve(term)
    return actual if _compatible(scope, actual, written) else written


def branch_value(tokens: list[Token], value: Declaration) -> Declaration:
    """A tactic producing an arm is elaborated after the expected result is known."""
    term = ungroup(tokens)
    if term and term[0].value == "by" and not value.witness and not value.predicate:
        return replace(value, deferred_projection="method")
    return value


def _chosen(values: list[Declaration]) -> Declaration:
    """A fallback has already constrained the element when the other arm is read."""
    return min(
        values, key=lambda v: {"method": 2, "parameter": 1}.get(v.deferred_projection or "", 0)
    )


def _product_arm(scope: ValueScope, first: Declaration, value: Declaration) -> bool:
    """An untyped tactic can wait for a concrete pair from another arm."""
    if value.witness or value.predicate or value.arity and value.arity.total:
        return False
    if value.deferred_projection == "method" and not value.receiver_type:
        return not value.inputs and not value.components
    return _matching_product(scope, first, value)


def _data_choice(scope: ValueScope, values: list[Declaration]) -> Declaration | None:
    # With no expected type the first concrete arm fixes even nested
    # aliases. Check all fields before carrying that choice across arms.
    first = _chosen(values)
    if product_type(scope, first) and all(_product_arm(scope, first, v) for v in values):
        return first
    return _abbreviations(scope, values)


def branch_type(scope: ValueScope, values: list[Declaration]) -> Declaration | None:
    """The first resolved function type constrains the remaining arms of a choice."""
    if len(values) < 2:
        return None
    if not values[0].inputs:
        return _data_choice(scope, values)
    for item in values:
        if not item.receiver_type or item.witness or item.arity and item.arity.total:
            return None
        if (
            item.inputs != values[0].inputs
            or scope._head(item.receiver_type, None).function_domain != item.inputs
        ):
            return None
    return _chosen(values)


def _abbreviations(scope: ValueScope, values: list[Declaration]) -> Declaration | None:
    """Related scalar aliases have no arrow signature to compare."""
    first = values[0]
    if not first.receiver_type or all(v.receiver_type == first.receiver_type for v in values):
        return None
    for item in values:
        if item.inputs or item.witness or item.predicate or item.arity and item.arity.total:
            return None
        if item.receiver_type != first.receiver_type and not related(
            scope, item.receiver_type, first.receiver_type
        ):
            return None
    return _chosen(values)

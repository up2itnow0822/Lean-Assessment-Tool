"""Read the remaining parameter layouts of a grouped or partly applied function."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import (
    Call,
    application,
    application_groups,
    atomic_arguments,
    lambda_call,
    operands,
    outer_pipes,
    placeholder,
    spine,
    split_at,
)
from .case_values import subject
from .constructor_types import input_shape
from .identifiers import canonical
from .local_terms import standard_arithmetic
from .mapped_wrappers import available, piped_method
from .model import Token
from .names import Declaration, Exports, Shape
from .operand_types import layouts, match_layout
from .prop_types import PropNames
from .sequence_literals import index_at, receiver_end
from .type_arguments import matched_operands, partition_arguments
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import complete_application

CallParts = tuple[list[Token], list[list[Token]]]
Input = tuple[list[Token], Shape]


def _identity(
    scope: PropNames, env: Exports, call: Call
) -> tuple[list[Token], Shape | None] | None:
    """An explicit type on id fixes its input before any later coercion."""
    signature = layouts()["id"]
    args = match_layout(signature, call, None)
    if not args or args.missing:
        return None
    typ = args.result_type(signature)
    value = args.values[-1].term
    if typ and not placeholder(typ):
        layout = input_shape(scope, typ, env)
        return (value, layout) if layout and not args.rest else None
    # Only the returned function receives these operands. Preserve each
    # group and decline an ungrouped pipe operand with its own arguments.
    if not atomic_arguments(args.rest) or any(len(operands(p)) != 1 for p in args.rest):
        return None
    return value + [t for part in args.rest for t in part], None


def identity_operand(
    scope: PropNames, env: Exports, term: list[Token]
) -> tuple[list[Token], Shape | None] | None:
    if (call := application(term)) and scope.operation(call.name, env) == "id":
        return _identity(scope, env, call)
    return None


def bare_value(scope: PropNames, env: Exports, term: list[Token]) -> list[Token]:
    """Peel only identities that leave the input type unconstrained."""
    term = ungroup(term)
    while len(term) > 1 and (inner := identity_operand(scope, env, term)) and not inner[1]:
        term = ungroup(inner[0])
    return term


def arithmetic_operands(scope: PropNames, term: list[Token]) -> list[list[Token]]:
    """In n + price t, the domain of price still constrains t independently."""
    if not 3 <= len(term) <= 96:
        return []
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if any(term[i].value in {"fun", "λ", "let", "have", "by", "if", "match", "do"} for i in outer):
        return []
    cuts = [i for i in outer if standard_arithmetic(term, i, scope)]
    return list(split_at(term, cuts)) if cuts else []


def grouped_receiver(scope: PropNames, term: list[Token]) -> list[Token]:
    """A field can consume a grouped call whose arguments have their own types."""
    if not any(t.value == "." for t in term):
        return []
    pairs = matching_pairs(term)
    if pipe := piped_method(scope, term, pairs):
        return term[:pipe]
    if term[0].value != "(":
        return []
    end = pairs.get(0, len(term)) + 1
    if end + 1 < len(term) and term[end].value == "." and term[end - 1].end == term[end].start:
        return term[:end]
    return []


def is_product_projection(name: str) -> bool:
    return name.removeprefix("_root_.") in {"Prod.fst", "Prod.snd"}


def _direct(term: list[Token]) -> bool:
    return (
        term[0].value != "("
        and not is_product_projection(canonical(term[0].value))
        and not any(t.value == "|>" for t in term)
    )


def callee_position(scope: PropNames, env: Exports, term: list[Token]) -> int:
    """Find a grouped getter or the callee after a forward pipe."""
    if _direct(term) or scope.operator_override("|>"):
        return 0
    parts = spine(term)
    if not parts or parts[0][0].kind != "ident":
        return 0
    name = canonical(parts[0][0].value)
    if len(parts) >= 2 and is_product_projection(name) and available(scope, env, name):
        arg = bare_value(scope, env, parts[1])
        if len(arg) == 1:
            return term.index(arg[0])
    return term.index(parts[0][0])


def supplied_to(key: str, term: list[Token]) -> list[list[Token]]:
    call = application(term)
    return call.args if call and call.name == key and not call.explicit else []


def _piped_field(term: list[Token], pos: int) -> CallParts | None:
    """The prefix through |>.fst is the callee, even after an explicit index proof."""
    if pos + 3 >= len(term) or term[pos + 2].value not in {"fst", "snd", "1", "2"}:
        return None
    args = operands(term[pos + 3 :])
    return (term[: pos + 3], args) if atomic_arguments(args) else None


def _piped(scope: PropNames, term: list[Token], pos: int) -> CallParts | None:
    """A forward pipe supplies one value to the entire right-hand side."""
    if not pos or pos + 1 == len(term) or scope.operator_override(term[pos].value):
        return None
    before, after = term[:pos], term[pos + 1 :]
    if term[pos].value == "|>":
        if after[0].value == ".":
            return _piped_field(term, pos)
        before, after = after, before
    # In x |> (Prod.fst pair) i the grouped projection selects the
    # callable. Both i and x are inputs to that same function.
    if before[0].value == "(":
        outer = group_indices(before, matching_pairs(before), 0, len(before))
        if partial := _ordinary(before, outer):
            return partial[0], [*partial[1], after]
    return before, [after]


def _selected(term: list[Token]) -> list[list[Token]]:
    """Keep the proof in fs[i]'h with the index, before the function's arguments."""
    pairs = matching_pairs(term)
    if term[0].kind != "ident" or not index_at(term, pairs, 1):
        return operands(term)
    end = receiver_end(term, pairs)
    while (
        end + 1 < len(term) and term[end].value == "." and term[end + 1].kind in {"ident", "number"}
    ):
        end += 2
    return [term[:end], *operands(term[end:])]


def _ordinary(term: list[Token], outer: list[int]) -> CallParts | None:
    parts = application_groups(term, outer)
    if len(parts) > 2 and parts[1][0].value in {".", "["}:
        parts = _selected(term)
    if len(parts) < 2 or not atomic_arguments(parts[1:]):
        return None
    return parts[0], parts[1:]


def staged_call(scope: PropNames, term: list[Token]) -> CallParts | None:
    """Separate a selected callable from the arguments to that callable."""
    term = ungroup(term)
    if len(term) < 2 or term[0].value in {"let", "have", "fun", "λ", "by", "if", "match", "do"}:
        return None
    pairs = matching_pairs(term)
    right, left = outer_pipes(term, pairs)
    if right >= 0 or left < len(term):
        return _piped(scope, term, left if left < len(term) else right)
    if term[0].value == "(" and (call := lambda_call(term, scope.notation.argument)):
        if not (extra := call[2]):
            return None
        return term[: term.index(extra[0][0])], extra
    return _ordinary(term, group_indices(term, pairs, 0, len(term)))


def _inputs(fn: Declaration, args: list[list[Token]]) -> Iterator[Input]:
    """A named argument can precede a missing index on a stored getter."""
    if fn.witness or fn.predicate or not fn.inputs:
        return
    pairs = list(matched_operands(fn.inputs, args, False))
    if len(pairs) != len(args):
        return
    named, _ = partition_arguments(args)
    complete = complete_application(fn.inputs, args, False)
    for param, arg in pairs:
        if not complete and param.name not in named:
            continue
        if param.shape and param.proof is False and not param.implicit:
            yield arg, param.shape


def staged_inputs(scope: PropNames, env: Exports, stage: CallParts) -> Iterator[Input]:
    """Determine each input in the function's own scope, before a result coercion."""
    head, args = stage
    if head[0].kind != "ident" and head[0].value != "(":
        return
    fn = subject(scope, env, head)
    values = list(_inputs(fn, args))
    if values or len(args) < 2:
        yield from values
        return
    # In Prod.fst pair (v₀ := value), the label belongs to the
    # selected function, not the projection or its implicit types.
    name = canonical(head[0].value)
    if (
        len(head) == 1
        and is_product_projection(name)
        and available(scope, env, name)
        and not partition_arguments(args[:1])[0]
    ):
        yield from _inputs(subject(scope, env, head + args[0]), args[1:])
        return
    # A generic getter may acquire a concrete final slot only once it
    # sees its receiver. Do not re-order named arguments when staging.
    if not partition_arguments(args)[0]:
        prefix = head + [t for part in args[:-1] for t in part]
        yield from _inputs(subject(scope, env, prefix), args[-1:])

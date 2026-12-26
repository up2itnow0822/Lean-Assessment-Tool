"""Keep only value types supported by each branch or collection operand."""

from __future__ import annotations

from collections.abc import Callable

from .application_terms import Call
from .case_fields import _DATA, _PROOF, _UNKNOWN, _container, same_receiver
from .identifiers import canonical, first_component
from .mapped_calls import common_inputs
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .sequence_literals import opener
from .type_arguments import matched_operands
from .type_terms import CONTAINERS, group_indices, matching_pairs, ungroup
from .value_scope import DATA_TYPES, ValueScope, literal_receiver


def empty_owner(scope: ValueScope, env: Exports, term: list[Token]) -> str:
    """A standard empty literal has no value from which to infer the element."""
    term = ungroup(term)
    if not term or len(term) > 3:
        return ""
    name = canonical(term[0].value)
    if (
        len(term) == 1
        and name.removeprefix("_root_.") in {"none", "Option.none"}
        and first_component(name) not in env
        and not scope._find(name, None)
    ):
        return "Option"
    if len(term) == opener(term) + 2 and (owner := literal_receiver(scope, term)):
        return owner.receiver_type.removeprefix("_root_.")
    return ""


def factory(
    scope: ValueScope, env: Exports, call: Call, read: Callable[[list[Token]], Declaration]
) -> Declaration | None:
    """The last argument of replicate or singleton supplies the stored item."""
    owner, _, name = call.name.removeprefix("_root_.").rpartition(".")
    if owner not in {"List", "Array", "Vector"} or name not in {"replicate", "singleton"}:
        return None
    if first_component(call.name) in env or scope._find(call.name, None):
        return None
    item = "a" if owner == "List" else "v"
    names = ("n", item) if name == "replicate" else (item,)
    slots = (Parameter("α", None, implicit=True),) + tuple(Parameter(v, False) for v in names)
    args = {slot.name: arg for slot, arg in matched_operands(slots, call.args, call.explicit)}
    if len(args) != len(call.args) or any(v not in args for v in names):
        return None
    return _container("_root_." + owner, [read(args[item])])


def _signature(item: Declaration) -> Parameters:
    if item.result_element_inputs:
        return item.result_element_inputs
    return item.components[0].inputs if item.components else ()


def _requires_input(item: Declaration) -> bool:
    return bool(item.arity and item.arity.required)


def shared_collection(parts: tuple[Declaration, ...]) -> Declaration | None:
    """Typed and inferred producers can describe the same collection differently."""
    name = parts[0].receiver_type.removeprefix("_root_.")
    if name not in CONTAINERS or any(
        item.receiver_type.removeprefix("_root_.") != name for item in parts
    ):
        return None
    shared = common_inputs([_signature(item) for item in parts])
    if not shared:
        return None
    if all(map(_requires_input, parts)):
        inputs = common_inputs([item.inputs for item in parts])
        if not inputs:
            return None
        return Declaration(
            False,
            receiver_type="_root_." + name,
            arity=parts[0].arity,
            inputs=inputs,
            result_element_inputs=shared,
        )
    if any(map(_requires_input, parts)):
        return None
    return _container("_root_." + name, [_common_element(parts, shared)])


def _common_element(parts: tuple[Declaration, ...], shared: Parameters) -> Declaration:
    """When two collections agree on inputs they can still use different method names."""
    elements = tuple(d.components[0] for d in parts if d.components)
    if len(elements) == len(parts) and same_receiver(elements):
        return elements[0]
    return Declaration(False, inputs=shared)


def _identical(parts: tuple[Declaration, ...]) -> bool:
    return all(v is parts[0] for v in parts)


def common(values: list[Declaration]) -> Declaration:
    """Keep roles shared by every alternative, down to each individual field."""
    # Two copies of an existing pair need only one comparison. Keep this
    # cache local so identity keys live no longer than their input objects.
    memo: dict[tuple[int, ...], Declaration] = {}

    def merge(parts: tuple[Declaration, ...]) -> Declaration:
        first = parts[0]
        if _identical(parts):
            return first
        key = tuple(map(id, parts))
        if key in memo:
            return memo[key]
        if len(memo) >= 256:
            return _UNKNOWN
        memo[key] = _UNKNOWN
        if all(v.witness for v in parts):
            result = _PROOF
        elif group := shared_collection(parts):
            result = group
        elif same_receiver(parts):
            result = first
        elif _same_container(parts):
            fields = zip(*(v.components for v in parts), strict=True)
            result = _container(first.receiver_type, [merge(column) for column in fields])
        elif all(map(_data_member, parts)):
            result = _DATA
        else:
            result = _UNKNOWN
        memo[key] = result
        return result

    return merge(tuple(values)) if values else _UNKNOWN


def _data_member(value: Declaration) -> bool:
    return value.data_result or value.receiver_type.removeprefix("_root_.") in DATA_TYPES


def _same_container(parts: tuple[Declaration, ...]) -> bool:
    first = parts[0]
    owner = first.receiver_type.removeprefix("_root_.")
    return bool(first.components) and all(
        v.receiver_type.removeprefix("_root_.") == owner
        and len(v.components) == len(first.components)
        for v in parts
    )


def _extended_cons(op: Token, right: Token) -> bool:
    return op.end == right.start and right.kind == "symbol" and right.value.isalnum()


def cons_value(
    scope: ValueScope, term: list[Token], resolve: Callable[[list[Token]], Declaration]
) -> Declaration | None:
    """Recover the element of a standard list constructor. Append has its own operator rules."""
    if not any(t.value == "::" for t in term) or scope.operator_override("::"):
        return None
    for i in group_indices(term, matching_pairs(term), 0, len(term)):
        word = term[i].value
        if word in {"|>", "<|", "$", "fun", "λ", "by", "then", "else", "let", "match"}:
            break
        if word == "::" and i and i + 1 < len(term):
            # Custom operators such as Multiset's `::ₘ` can span several tokens.
            if _extended_cons(term[i], term[i + 1]):
                return None
            return _container("_root_.List", [resolve(term[:i])])
    return None

"""Resolve the roles of primitives and names in a dependent type's local scope."""

from __future__ import annotations

from bisect import bisect_left

from .application_terms import Call, application, direct_hole
from .call_groups import function_alias
from .case_values import subject
from .identifiers import canonical, first_component
from .input_roles import local_inputs
from .model import Span, Token
from .names import Declaration, Exports, Parameter, Parameters, TypeArguments
from .nested import Nested
from .prop_types import PropNames
from .resolution import PRIMITIVES
from .signature_functions import typed_callback
from .type_arguments import matched_operands
from .type_terms import matching_pairs, ungroup
from .value_scope import whole_application

# The Lean classes for order and membership take values in Type, not
# arbitrary Sorts. A proof may still occur inside one of those values.
DATA_RELATIONS = {
    "LT.lt",
    "GT.gt",
    "LE.le",
    "GE.ge",
    "Dvd.dvd",
    "Membership.mem",
    "Subset",
    "SSubset",
    "HasSubset.Subset",
    "HasSSubset.SSubset",
}


def primitive_inputs(call: Call, decl: Declaration) -> Parameters:
    """The length of a finite type is a value even inside a proof parameter."""
    name = call.name.removeprefix("_root_.")
    if decl is PRIMITIVES.get(name):
        if name == "Fin":
            return (Parameter("n", False),)
        if name == "Vector":
            return Parameter("α", False), Parameter("n", False)
    return ()


def type_input(signature: TypeArguments, call: Call) -> list[Token]:
    """An explicit result type can settle a tactic goal without reading the tactic."""
    for slot, arg in matched_operands(signature.slots, call.args, call.explicit):
        if slot.implicit and slot.name == signature.direct_result:
            return arg
    return []


def callback_locals(
    scope: PropNames,
    local: Exports,
    elements: dict[int, Parameters],
    fields: list[tuple[str, list[Token]]],
    head: list[Token],
) -> Exports:
    _, env = local_inputs(scope, fields, local)
    for name, domain in fields:
        if domain and any(t.value in {"→", "->"} for t in domain):
            env[name] = typed_callback(scope, domain, local)
    for token in head:
        if inputs := elements.get(token.start):
            key = canonical(token.value)
            env[key] = function_alias(env[key], inputs)
    return env


def consumed(scope: PropNames, term: list[Token]) -> list[Token]:
    """The receiver of a final projection can contain a complete callback."""
    if len(term) <= 3 or term[-2].value != "." or not any(t.value in {"fun", "λ"} for t in term):
        return []
    if term[-3].value == "|>" and not scope.notation.defines("|"):
        return term[:-3]
    if term[0].value == "(" and matching_pairs(term).get(0) == len(term) - 3:
        return term[:-2]
    return []


def _known_result(scope: PropNames, owner: Declaration, local: Exports, inner: list[Token]) -> bool:
    if not owner.receiver_type:
        return False
    # A local value can itself be callable. When only the name of a
    # function type is known, (f s).run need not be a method on that type.
    call = application(inner)
    if call and call.args and owner is local.get(call.name):
        result = scope._head(owner.receiver_type, None)
        return not result.function_domain and whole_application(inner, owner)
    return not owner.arity or owner.arity.accepts(0)


def _group(
    scope: PropNames, local: Exports, term: list[Token], receivers: dict[int, Declaration]
) -> Token | None:
    end = matching_pairs(term).get(0, len(term))
    if end + 1 >= len(term) or term[end + 1].value not in {".", "|>"}:
        return None
    inner = ungroup(term[: end + 1])
    if len(inner) == 1:
        return inner[0]
    if len(inner) <= 96:
        owner = subject(scope, local, term[: end + 1])
        if _known_result(scope, owner, local, inner):
            receivers[term[0].start] = owner
    return None


def _piped(scope: PropNames, local: Exports, term: list[Token]) -> Declaration | None:
    end = matching_pairs(term).get(1, 1) + 1
    if end + 1 >= len(term) or term[end].value != "|>" or term[end + 1].value != ".":
        return None
    value = scope._identity(term[:end], local)
    return subject(scope, local, value) if value else None


def remember_receiver(
    scope: PropNames, local: Exports, receivers: dict[int, Declaration], term: list[Token]
) -> None:
    """Keep the binding that was in scope before leaving a nested expression."""
    if not term or not local:
        return
    token = term[0]
    if token.value == "(" and len(term) > 2:
        if not (base := _group(scope, local, term, receivers)):
            return
        token = base
    if token.value in {"id", "_root_.id"} and (owner := _piped(scope, local, term)):
        receivers[token.start] = owner
        return
    if token.kind == "ident":
        name = first_component(canonical(token.value))
        if name in local:
            receivers[token.start] = local[name]


def mark_hole(arg: list[Token], n: Nested) -> None:
    """Keep a tactic with a known data goal and locate a direct placeholder."""
    if arg and arg[0].value == "by":
        index = next(i for i, t in enumerate(n.tokens) if t.start == arg[0].start)
        n.data.add(index)
    if (hole := direct_hole(arg)) and (
        n.body >= len(n.tokens) or hole.start < n.tokens[n.body].start
    ):
        n.program.signature_holes.add(hole.start)


def field_arguments(n: Nested, matched: list[tuple[Parameter, list[Token]]]) -> None:
    """Translate only contiguous operands back to their original source positions."""
    if n.semantic.version:
        return
    for slot, arg in matched:
        if not slot.shape or not arg or arg[0].value not in {"⟨", "{", "("}:
            continue
        first = bisect_left(n.tokens, arg[0].start, key=lambda t: t.start)
        end = first + len(arg)
        if end <= len(n.tokens) and n.tokens[first:end] == arg:
            n.argument(first, end, False, slot.shape)


def term_span(term: list[Token]) -> Span:
    return term[0].start, term[-1].end

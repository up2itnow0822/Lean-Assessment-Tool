"""Resolve the roles of primitives and names in a dependent type's local scope."""

from __future__ import annotations

from .application_terms import Call
from .call_groups import function_alias
from .identifiers import canonical, first_component
from .input_roles import local_inputs
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters, TypeArguments
from .nested import Nested
from .prop_types import PropNames
from .resolution import PRIMITIVES
from .signature_functions import typed_callback
from .type_arguments import matched_operands
from .type_terms import matching_pairs, ungroup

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


def remember_receiver(local: Exports, receivers: dict[int, Declaration], term: list[Token]) -> None:
    """Keep the binding that was in scope before leaving a nested expression."""
    if not term or not local:
        return
    token = term[0]
    if token.value == "(" and len(term) > 2:
        end = matching_pairs(term).get(0, len(term))
        if end + 1 >= len(term) or term[end + 1].value not in {".", "|>"}:
            return
        inner = ungroup(term[: end + 1])
        if len(inner) != 1:
            return
        token = inner[0]
    if token.kind == "ident":
        name = first_component(canonical(token.value))
        if name in local:
            receivers[token.start] = local[name]


def mark_hole(arg: list[Token], n: Nested) -> None:
    """Keep a tactic with a known data goal and locate a direct placeholder."""
    if arg and arg[0].value == "by":
        index = next(i for i, t in enumerate(n.tokens) if t.start == arg[0].start)
        n.data.add(index)
    if not arg or arg[-1].value not in {"sorry", "admit"}:
        return
    words = [t.value for t in arg[:-1]]
    if words not in ([], ["by", "exact"], ["by"]):
        return
    n.program.signature_holes.add(arg[-1].start)

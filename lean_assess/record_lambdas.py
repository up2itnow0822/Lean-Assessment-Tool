"""Track record slots of a local function across partial and piped calls."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from typing import NamedTuple

from .application_terms import Call, atomic_arguments, placeholder, spine
from .case_values import declared
from .constructor_types import input_shape
from .identifiers import canonical
from .input_roles import lambda_binders
from .mapped_calls import apply_inputs
from .model import Token
from .names import Arity, Declaration, Exports, Parameter, Parameters, Shape
from .prop_types import PropNames
from .record_calls import Input
from .specialization import callback_parts
from .type_arguments import matched_operands
from .type_terms import ungroup

InputReader = Callable[[PropNames, Exports, list[Token], Shape | None], Iterator[Input]]


class RecordLambda(NamedTuple):
    slots: Parameters
    args: list[list[Token]]
    body: list[Token]
    pending: Declaration | None

    def supplied(self, result: Shape | None = None) -> Iterator[Input]:
        for param, arg in matched_operands(self.slots, self.args, False):
            if param.shape:
                yield arg, param.shape
        if result and not self.pending:
            yield self.body, result


def _signature(
    scope: PropNames,
    env: Exports,
    params: list[tuple[str, list[Token]]],
    body: list[Token],
    inputs: InputReader,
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
    for arg, shape in inputs(scope, local, body, None):
        term = ungroup(arg)
        if len(term) == 1 and term[0].kind == "ident":
            fixed.setdefault(canonical(term[0].value), shape)
    slots = []
    for name, _ in params:
        label = canonical(name)
        layout = fixed.get(label)
        slots.append(Parameter(label, False if layout else None, shape=layout))
    return tuple(slots)


def _parts(term: list[Token]) -> tuple[list[Token], list[list[Token]]] | None:
    """Use the original group boundaries, including the last argument of a pipe."""
    term = ungroup(term)
    if not term or len(term) > 192 or not any(t.value in {"fun", "λ"} for t in term):
        return None
    if term[0].value in {"fun", "λ"}:
        return term, []
    groups = spine(term)
    if not groups or not atomic_arguments(groups[1:]):
        return None
    return ungroup(groups[0]), groups[1:]


def record_lambda(
    scope: PropNames, env: Exports, term: list[Token], inputs: InputReader
) -> RecordLambda | None:
    """Only the formal parameters of this lambda consume its supplied arguments."""
    if not (applied := _parts(term)):
        return None
    if not (parts := callback_parts(applied[0])):
        return None
    params = lambda_binders(parts[0])
    args = applied[1]
    if len(params) < max(2, len(args)):
        return None
    names = [canonical(name) for name, _ in params if name != "_"]
    if len(set(names)) != len(names):
        return None
    slots = _signature(scope, env, params, parts[1], inputs)
    if not any(slot.shape for slot in slots):
        return None
    rest = apply_inputs(slots, Call("", args, False)) if args else slots
    if len(rest) + len(args) != len(slots):
        return None
    fn = None
    if rest:
        fn = Declaration(False, inputs=rest, data_result=True, arity=Arity(len(rest), len(rest)))
    return RecordLambda(slots, args, parts[1], fn)

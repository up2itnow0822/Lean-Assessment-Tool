"""Role signatures shared by saved calls in programs and their dependent types."""

from __future__ import annotations

from dataclasses import dataclass

from .call_groups import Supplied
from .identifiers import canonical
from .input_links import as_value
from .input_roles import function_inputs
from .model import Token
from .names import Exports, Parameters, Shape, Signature
from .type_arguments import partition_arguments
from .value_scope import ValueScope


def callback_signature(
    typ: list[Token], props: ValueScope, local: Exports, prefix: Parameters = ()
) -> Signature | None:
    """Resolve the result type after the written parameters of a local helper."""
    rest, result = function_inputs(props, typ, local)
    fields = prefix + rest
    if not fields:
        return None
    proves = props.proposition(typ, result)
    if proves or any(p.proof is not None for p in fields):
        return Signature(fields, proves)
    return None


@dataclass(frozen=True, slots=True)
class Value:
    signature: Signature | None = None
    fields: tuple[Value, ...] = ()


UNKNOWN = Value()


_FIRST = {"1", "fst"}
_SECOND = {"2", "snd"}


def other_method(dot: Token, field: Token) -> bool:
    """Only a projection of a product can use a saved pair's component signature."""
    return dot.value == "." and canonical(field.value) not in _FIRST | _SECOND


def projections(head: list[Token], parts: list[list[Token]]) -> list[str] | None:
    """Take only adjoining pair projections from the arguments.

    Other methods have their own receiver lookup. Recognize them before
    evaluating the head so that grouped chains need no repeated prefix scans.
    """
    fields = []
    last = head[-1]
    taken = 0
    while taken + 1 < len(parts):
        dot, member = parts[taken][0], parts[taken + 1][0]
        if dot.value != "." or last.end != dot.start:
            break
        if other_method(dot, member):
            return None
        fields.append(canonical(member.value))
        last = member
        taken += 2
    del parts[:taken]
    return fields


def component(value: Value, part: str) -> Value:
    if len(value.fields) < 2:
        return UNKNOWN
    if part in _FIRST:
        return value.fields[0]
    if part in _SECOND:
        return value.fields[1] if len(value.fields) == 2 else Value(fields=value.fields[1:])
    return UNKNOWN


def select(value: Value, fields: list[str]) -> Value:
    """Apply a path of projections to the stored value of a tuple."""
    for part in fields:
        value = component(value, part)
    return value


def _roles(
    sig: Signature | None,
) -> tuple[bool, tuple[tuple[bool | None, bool, Shape | None], ...]] | None:
    if sig is None:
        return None
    return sig.proves, tuple((p.proof, p.implicit, p.shape) for p in sig.inputs)


def choice(values: list[Value]) -> Value:
    """A branch can rename its binders without changing the type of a function.

    Lean uses the first branch's parameter names for a later named application.
    Keep those names and their dependencies only when every alternative agrees
    on the argument positions. Compare each component of a product separately.
    """
    return _choice(values, {}, 0)


def _compatible(values: list[Value]) -> bool:
    roles = _roles(values[0].signature)
    return roles is not None and all(_roles(v.signature) == roles for v in values[1:])


def _choice(values: list[Value], seen: dict[tuple[int, ...], Value], depth: int) -> Value:
    """Local pairs can share arbitrarily deep subtrees. Visit each combination once."""
    first = values[0]
    if all(v is first for v in values):
        return first
    if not first.fields:
        return first if _compatible(values) else UNKNOWN
    if depth >= 32 or len(seen) >= 4096 or any(len(v.fields) != len(first.fields) for v in values):
        return UNKNOWN
    key = tuple(map(id, values))
    if key not in seen:
        fields = zip(*(v.fields for v in values), strict=True)
        seen[key] = Value(fields=tuple(_choice(list(items), seen, depth + 1) for items in fields))
    return seen[key]


def remaining(sig: Signature, args: list[list[Token]], explicit: bool) -> Value:
    if not args:
        return Value(Signature(as_value(sig.inputs, explicit), sig.proves))
    named, ordinary = partition_arguments(args)
    group = Supplied(
        [(v[0].start, v[-1].end) for v in ordinary if v],
        {k: (v[0].start, v[-1].end) for k, v in named.items() if v},
    )
    rest = group.residual(sig.inputs, explicit)
    return Value(Signature(rest, sig.proves)) if rest else UNKNOWN

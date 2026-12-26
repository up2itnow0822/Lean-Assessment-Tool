"""Role signatures shared by saved calls in programs and their dependent types."""

from __future__ import annotations

from dataclasses import dataclass

from .applications import Signature
from .call_groups import Supplied
from .input_links import as_value
from .input_roles import function_inputs
from .model import Token
from .names import Exports, Parameters
from .prop_types import PropNames
from .type_arguments import partition_arguments


def callback_signature(
    typ: list[Token], props: PropNames, local: Exports, prefix: Parameters = ()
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


def component(value: Value, part: str) -> Value:
    if len(value.fields) < 2:
        return UNKNOWN
    if part in {"1", "fst"}:
        return value.fields[0]
    if part in {"2", "snd"}:
        return value.fields[1] if len(value.fields) == 2 else Value(fields=value.fields[1:])
    return UNKNOWN


def _roles(sig: Signature | None) -> tuple[bool, tuple[tuple[bool | None, bool], ...]] | None:
    if sig is None:
        return None
    return sig.proves, tuple((p.proof, p.implicit) for p in sig.inputs)


def choice(values: list[Value]) -> Value:
    """A branch can rename its binders without changing the type of a function.

    Lean uses the first branch's parameter names for a later named application.
    Keep those names and their dependencies only when every alternative agrees
    on the argument positions. Compare each component of a product separately.
    """
    first = values[0]
    if first.fields and all(len(v.fields) == len(first.fields) for v in values):
        fields = zip(*(v.fields for v in values), strict=True)
        return Value(fields=tuple(choice(list(items)) for items in fields))
    roles = _roles(first.signature)
    return first if roles and all(_roles(v.signature) == roles for v in values) else UNKNOWN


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

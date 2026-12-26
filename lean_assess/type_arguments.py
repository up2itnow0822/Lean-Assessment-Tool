"""Read directly declared type arguments of functions used in other signatures."""

from __future__ import annotations

import json
from collections.abc import Callable, Iterable, Iterator
from enum import Enum, auto
from functools import cache
from pathlib import Path
from typing import Protocol, TypeVar

from .domain_names import free_references
from .identifiers import canonical
from .model import Token
from .names import Declaration, TypeArguments, TypeSlot, Variable
from .type_terms import codomain, ungroup


@cache
def _init_types() -> dict[str, TypeArguments]:
    """Load only when a later type depends on an argument with a default."""
    table = Path(__file__).with_name("init-types.txt")
    entries = map(json.loads, table.read_text(encoding="utf-8").splitlines())
    return {
        name: TypeArguments(tuple(TypeSlot(*slot) for slot in slots), tuple(output), direct)
        for name, slots, output, direct in entries
    }


def signature_of(name: str, decl: Declaration | None) -> TypeArguments | None:
    """A project declaration wins, even if its inputs all have concrete types."""
    if decl and (decl.type_arguments or decl.arity):
        return decl.type_arguments
    return _init_types().get(name.removeprefix("_root_."))


class Context(Enum):
    # The surrounding application inserts the operand's inferred type.
    INFER = auto()
    # The operand elaborates independently but its type is not itself inserted.
    OPEN = auto()
    # A concrete expected type also fixes a nested identity or constructor.
    FIXED = auto()


class TypeScope(Protocol):
    def auto_type(self, name: str) -> bool: ...

    def section_variable(self, name: str) -> Variable | None: ...


def _identifier(typ: list[Token]) -> str:
    field = ungroup(typ)
    return canonical(field[0].value) if len(field) == 1 and field[0].kind == "ident" else ""


def _variable(typ: list[Token]) -> tuple[str, bool]:
    """In an input of type Option α the element determines α, not the outer value."""
    term = ungroup(typ)
    if len(term) == 2 and term[0].kind == "ident":
        return _identifier(term[1:]), True
    return _identifier(term), False


def _implicit(scope: TypeScope, name: str, bound: dict[str, bool]) -> bool:
    if name in bound:
        return bound[name]
    if section := scope.section_variable(name):
        return section.implicit
    return scope.auto_type(name)


def _outputs(
    direct: dict[str, str], result: list[Token], body: list[Token]
) -> tuple[tuple[str, ...], str]:
    """Which inputs can the result fix? Is the result exactly one such variable?"""
    if result:
        names = codomain(result)
        keys = tuple(canonical(w) for w in names if canonical(w) in direct.values())
        return keys, keys[0] if keys and len(names) == 1 else ""
    inferred = direct.get(_identifier(body))
    return ((inferred,), inferred) if inferred else ((), "")


def _same_domain(domains: list[list[Token]], result: list[Token]) -> bool:
    """A unary wrapper with the same written type on both sides preserves the receiver."""
    if len(domains) != 1:
        return False
    typ = ungroup(domains[0])
    if not 1 <= len(typ) <= 2 or any(t.kind != "ident" for t in typ):
        return False
    return [t.value for t in typ] == [t.value for t in ungroup(result)]


def _constrained_variable(
    scope: TypeScope, typ: list[Token], implicit: bool, bound: dict[str, bool]
) -> tuple[str, bool]:
    key, nested = _variable(typ)
    if implicit or not key or not _implicit(scope, key, bound):
        return "", nested
    return key, nested


def generic_inputs(
    scope: TypeScope,
    groups: Iterable[tuple[list[tuple[str, list[Token]]], bool]],
    result: list[Token],
    body: list[Token],
) -> TypeArguments | None:
    """Remember which input types are single implicit parameters.

    In preserve {α} (value : α) := value the argument determines α.
    For (value : Option α), only its element type can determine α.
    """
    bound: dict[str, bool] = {}
    slots = []
    direct: dict[str, str] = {}
    domains = []
    for fields, implicit in groups:
        if not fields:
            break
        if not implicit:
            domains.extend(typ for _, typ in fields)
        key, nested = _constrained_variable(scope, fields[0][1], implicit, bound)
        if key and key not in bound:
            slots.append(TypeSlot(key, True))
            bound[key] = True
        for label, _ in fields:
            label = canonical(label)
            bound[label] = implicit
            slots.append(TypeSlot(label, implicit, key, nested))
            if key:
                direct[label] = key
    if not direct:
        return None
    return TypeArguments(
        tuple(slots), *_outputs(direct, result, body), _same_domain(domains, result)
    )


def partition_arguments(
    args: list[list[Token]],
) -> tuple[dict[str, list[Token]], Iterator[list[Token]]]:
    """Remove argument labels without breaking parenthesized positional expressions."""
    positional = []
    named = {}
    for arg in args:
        if len(arg) > 4 and arg[0].value == "(" and arg[2].value == ":=":
            named[canonical(arg[1].value)] = arg[3:-1]
        else:
            positional.append(arg)
    return named, iter(positional)


class _Input(Protocol):
    @property
    def name(self) -> str: ...

    @property
    def implicit(self) -> bool: ...


Slot = TypeVar("Slot", bound=_Input)


def matched_operands(
    slots: tuple[Slot, ...], args: list[list[Token]], explicit: bool
) -> Iterator[tuple[Slot, list[Token]]]:
    """Match labels first, then consume positions in order, including implicits with @."""
    named, positional = partition_arguments(args)
    for slot in slots:
        value = named.pop(slot.name, None)
        if value is None and (explicit or not slot.implicit):
            value = next(positional, None)
        if value:
            yield slot, value


def result_operands(
    signature: TypeArguments, args: list[list[Token]], explicit: bool
) -> Iterator[list[Token]]:
    """Operands with the result's own type, only on a fully applied function."""
    if not signature.direct_result:
        return
    pairs = list(matched_operands(signature.slots, args, explicit))
    expected = sum(explicit or not slot.implicit for slot in signature.slots)
    supplied = sum(explicit or not slot.implicit for slot, _ in pairs)
    if len(pairs) != len(args) or expected != supplied:
        return
    for slot, arg in pairs:
        if not slot.implicit and not slot.nested and slot.variable == signature.direct_result:
            yield arg


def _constraints(
    matched: list[tuple[TypeSlot, list[Token]]],
    formals: frozenset[str],
    flexible: Callable[[list[Token]], bool],
) -> Iterator[str]:
    """Inside a lambda, a later concrete argument can fix a still unknown formal."""
    for slot, value in matched:
        if (
            slot.variable
            and not slot.implicit
            and not flexible(value)
            and not any(name in formals for _, name in free_references(value))
        ):
            yield slot.variable


def project_operands(
    signature: TypeArguments,
    args: list[list[Token]],
    context: Context,
    explicit: bool,
    formals: frozenset[str],
    flexible: Callable[[list[Token]], bool],
) -> Iterator[tuple[list[Token], Context]]:
    """Match ordinary and named arguments in the function's own binder order."""
    fixed = set(signature.result) if context == Context.FIXED else set()
    matched = list(matched_operands(signature.slots, args, explicit))
    if formals:
        fixed.update(_constraints(matched, formals, flexible))
    for (label, implicit, key, nested), value in matched:
        if implicit:
            if not flexible(value):
                fixed.add(label)
            yield value, Context.OPEN
        elif key and key not in fixed:
            yield value, Context.OPEN if nested else Context.INFER
            if not flexible(value):
                fixed.add(key)
        else:
            yield value, Context.FIXED

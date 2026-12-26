"""Recognize data recursors in bounds such as Fin (Nat.rec ...).

For Nat.rec the zero case returns the motive immediately, the step after
two binders. A partial call need not have the same role as a complete one.
"""

from __future__ import annotations

import json
from functools import cache
from pathlib import Path
from typing import NamedTuple

from .application_terms import Call
from .applications import Signature
from .call_values import callback_signature
from .identifiers import first_component
from .input_roles import lambda_binders, local_inputs
from .model import Token
from .names import Exports, Parameter
from .prop_types import PropNames
from .specialization import lambda_parts
from .type_arguments import matched_operands


class _Slot(NamedTuple):
    name: str
    implicit: bool
    kind: str


class Operand(NamedTuple):
    value: list[Token]
    local: Exports
    role: bool | None


class Elimination(NamedTuple):
    proof: bool
    operands: list[Operand]


@cache
def _recursors() -> dict[str, tuple[_Slot, ...]]:
    rows = Path(__file__).with_name("init-recursors.txt").read_text(encoding="utf-8")
    return {
        name: tuple(_Slot(*entry) for entry in slots)
        for name, slots in map(json.loads, rows.splitlines())
    }


def recursor_slots(scope: PropNames, env: Exports, name: str) -> tuple[_Slot, ...]:
    if not name.endswith((".rec", ".casesOn", ".recOn")):
        return ()
    root = name.removeprefix("_root_.")
    slots = _recursors().get(root)
    if not slots or first_component(name) in env or scope._find(name, None):
        return ()
    # The compiler generates a new set of recursors for a project inductive.
    return () if scope._visible(root.rpartition(".")[0]) else slots


def _target(
    scope: PropNames, env: Exports, slots: tuple[_Slot, ...], call: Call
) -> Signature | None:
    """The motive may return a function, even after the recursor has consumed its subject."""
    for slot, value in matched_operands(slots, call.args, call.explicit):
        if (
            slot.kind == "motive"
            and (parts := lambda_parts(value))
            and (fields := lambda_binders(parts[0]))
        ):
            _, local = local_inputs(scope, fields, env)
            return callback_signature(parts[1], scope, local)
    return None


def recursor_signature(scope: PropNames, env: Exports, call: Call) -> Signature | None:
    slots = recursor_slots(scope, env, call.name)
    if not slots or not (target := _target(scope, env, slots, call)):
        return None
    head = tuple(Parameter(s.name, False, s.implicit, defaulted=False) for s in slots)
    return Signature(head + target.inputs, target.proves)


def _arguments(scope: PropNames, env: Exports, call: Call) -> list[tuple[_Slot, list[Token]]]:
    slots = recursor_slots(scope, env, call.name)
    if not slots:
        return []
    pairs = list(matched_operands(slots, call.args, call.explicit))
    if len(pairs) < len(call.args) and (target := _target(scope, env, slots, call)):
        extra = tuple(
            _Slot(
                p.name,
                p.implicit,
                "proof" if p.proof else "data" if p.proof is False else "untyped",
            )
            for p in target.inputs
        )
        pairs = list(matched_operands(slots + extra, call.args, call.explicit))
    matched = {s for s, _ in pairs}
    if len(pairs) != len(call.args) or any(not s.implicit and s not in matched for s in slots):
        return []
    return pairs


def _after_binders(
    scope: PropNames, env: Exports, value: list[Token], count: int
) -> tuple[Exports, list[Token]] | None:
    while count > 0:
        parts = lambda_parts(value)
        if not parts or not (fields := lambda_binders(parts[0])) or len(fields) > count:
            return None
        _, env = local_inputs(scope, fields, env)
        count -= len(fields)
        value = parts[1]
    return env, value


def _role(scope: PropNames, env: Exports, value: list[Token]) -> bool | None:
    parts = lambda_parts(value)
    if not parts or not (fields := lambda_binders(parts[0])):
        return None
    _, local = local_inputs(scope, fields, env)
    return scope.role(parts[1], local)


def elimination(
    scope: PropNames, env: Exports, call: Call, required: bool | None
) -> Elimination | None:
    args = _arguments(scope, env, call)
    if not args:
        return None
    motive = next((arg for slot, arg in args if slot.kind == "motive"), [])
    role = _role(scope, env, motive) if motive else None
    if role is True:
        return Elimination(True, [])
    items = []
    for slot, arg in args:
        if slot.kind in {"data", "proof", "untyped"}:
            items.append(
                Operand(arg, env, None if slot.kind == "untyped" else slot.kind == "proof")
            )
        elif slot.kind != "motive":
            if branch := _after_binders(scope, env, arg, int(slot.kind)):
                items.append(Operand(branch[1], branch[0], role if role is not None else required))
            else:
                items.append(Operand(arg, env, role))
    return Elimination(False, items)

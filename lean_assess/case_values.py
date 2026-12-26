"""Give each local pattern its own input type before visiting an equality."""

from __future__ import annotations

from dataclasses import replace

from .application_terms import atoms, data_result, placeholder
from .case_terms import Arm, pattern_label, pattern_parts, separate
from .identifiers import canonical, first_component
from .local_terms import proof_value
from .model import Token
from .names import Declaration, Exports, TypeArguments
from .prop_types import PropNames
from .signature_terms import Call, annotated, application, tactic_result
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import ungroup

# Only the core constructors below carry their type arguments injectively.
# A reducible user function can wrap or discard its parameter entirely.
CONSTRUCTORS = {
    "PLift.up": "PLift",
    "ULift.up": "ULift",
    "some": "Option",
    "Option.some": "Option",
    "Prod.mk": "Prod",
    "PProd.mk": "PProd",
    "Sum.inl": "Sum",
    "Sum.inr": "Sum",
    "PSum.inl": "PSum",
    "PSum.inr": "PSum",
    "List.cons": "List",
}
FAMILIES = set(CONSTRUCTORS.values())

_UNKNOWN = Declaration(False)
_DATA = Declaration(False, data_result=True)
_PROOF = Declaration(False, witness=True)


def _container(name: str, fields: list[Declaration]) -> Declaration:
    return Declaration(False, receiver_type=name, data_result=True, components=tuple(fields))


def declared(
    scope: PropNames, typ: list[Token], env: Exports, header: list[Token] | None = None
) -> Declaration:
    """Remember the types of nested fields, in their original lexical scope."""
    decl = scope.typed_value(typ, env, header)
    if not typ or header or decl.witness:
        return decl
    term = ungroup(typ)
    if len(parts := separate(term, "×")) > 1:
        return _container("Prod", [declared(scope, t, env) for t in parts])
    fields = atoms(term)
    if not fields:
        return decl
    name = canonical(fields[0][0].value)
    owner = name.removeprefix("_root_.")
    if owner not in FAMILIES or name in env or scope._visible(name):
        return decl
    return replace(
        decl, data_result=True, components=tuple(declared(scope, f, env) for f in fields[1:])
    )


def _constructor(
    scope: PropNames, env: Exports, call: Call, decl: Declaration, depth: int
) -> Declaration:
    name = call.name
    shadowed = first_component(name) in env
    sig = decl.type_arguments if shadowed else signature_of(name, decl)
    if not sig:
        return decl
    if sig.direct_result:
        values = list(result_operands(sig, call.args, call.explicit))
        return subject(scope, env, values[0], depth + 1) if len(values) == 1 else decl
    owner = CONSTRUCTORS.get(name.removeprefix("_root_."))
    if not owner or shadowed or scope._visible(name):
        return decl
    return _pack(scope, env, call, sig, owner, depth)


def _pack(
    scope: PropNames, env: Exports, call: Call, sig: TypeArguments, owner: str, depth: int
) -> Declaration:
    fields = [
        subject(scope, env, arg, depth + 1)
        for slot, arg in matched_operands(sig.slots, call.args, call.explicit)
        if not slot.implicit
    ]
    if len(fields) != sum(not slot.implicit for slot in sig.slots):
        return _UNKNOWN
    if call.name.endswith(".inr"):
        fields.insert(0, _UNKNOWN)
    return _container(owner, fields)


def subject(scope: PropNames, env: Exports, tokens: list[Token], depth: int = 0) -> Declaration:
    """Inspect the subject outside the branch. Do not consult the new binder yet."""
    if depth >= 24:
        return _UNKNOWN
    term, typ = annotated(tokens)
    if typ and not placeholder(typ):
        return declared(scope, typ, env)
    if not term:
        return _UNKNOWN
    return _value(scope, env, term, depth)


def _value(scope: PropNames, env: Exports, term: list[Token], depth: int) -> Declaration:
    if scope.proof_alias(term, env) or proof_value(term, scope, env):
        return _PROOF
    if len(items := separate(term)) > 1:
        return _container("Prod", [subject(scope, env, x, depth + 1) for x in items])
    if data_result(term):
        return _DATA
    if (tactic := tactic_result(term)) and not tactic[0]:
        return subject(scope, env, tactic[1], depth + 1)
    if not (call := application(term)):
        return _UNKNOWN
    decl = scope._head(call.name, env)
    return _constructor(scope, env, call, decl, depth) if call.args else decl


def _items(value: Declaration, tag: str, size: int) -> tuple[Declaration, ...]:
    if tag == "@":
        return (value,) * size
    owner = value.receiver_type.removeprefix("_root_.")
    fields = value.components
    if owner in {"Sum", "PSum"}:
        index = int(tag.rpartition(".")[-1] == "inr")
        return fields[index : index + 1]
    if owner == "List":
        item = fields[0] if fields else _DATA
        return (item, value) if tag in {"::", "List.cons", "cons"} else (item,) * size
    if len(fields) == size:
        return fields
    if owner in {"Prod", "Option", "ULift"}:
        return (_DATA,) * size
    if owner == "Subtype":
        return _DATA, _PROOF
    return ()


def _introduce(pattern: list[Token], value: Declaration, bound: Exports) -> None:
    """Even an unknown field shadows an outer declaration with the same name."""
    pending = [(pattern, value)]
    while pending:
        part, field = pending.pop()
        term = ungroup(part)
        if label := pattern_label(term):
            bound[canonical(label.value)] = field
        else:
            tag, parts = pattern_parts(term)
            fields = _items(field, tag, len(parts))
            for i, child in enumerate(parts):
                pending.append((child, fields[i] if i < len(fields) else _UNKNOWN))


def introductions(arm: Arm, scope: PropNames, env: Exports) -> Exports:
    """Grouped alternatives must agree on any name used by their common result."""
    inputs = [subject(scope, env, item) for item in arm.subjects]
    proof = {canonical(t.value): _PROOF for t in arm.equations}
    rows = []
    for patterns in arm.alternatives:
        bound: Exports = {}
        for i, pattern in enumerate(patterns):
            _introduce(pattern, inputs[i] if i < len(inputs) else _UNKNOWN, bound)
        rows.append(bound)
    for name in {name for row in rows for name in row}:
        values = [row.get(name, _UNKNOWN) for row in rows]
        proof[name] = values[0] if all(v == values[0] for v in values) else _UNKNOWN
    return proof

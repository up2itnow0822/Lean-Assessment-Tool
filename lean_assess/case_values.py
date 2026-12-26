"""Give each local pattern its own input type before visiting an equality."""

from __future__ import annotations

from dataclasses import replace

from .application_terms import applied_lambda, atomic_arguments, atoms, data_result, placeholder
from .case_fields import (
    _DATA,
    _FIELDS,
    _PROOF,
    _UNKNOWN,
    CONSTRUCTORS,
    FAMILIES,
    _container,
    _introduce,
    _sequence,
)
from .case_terms import Arm, alternatives, separate
from .choice_values import common, cons_value, empty_owner, factory
from .collection_types import transformed
from .identifiers import canonical, components, first_component
from .input_links import as_value
from .local_terms import proof_value
from .mapped_aliases import identity_type
from .mapped_calls import returned_call
from .mapped_wrappers import piped_method
from .model import Token
from .names import Declaration, Exports, TypeArguments
from .operator_results import numeral, operator_result
from .selected_values import accessor, after_select, core_value, select
from .sequence_literals import opener
from .signature_terms import Call, annotated, application, tactic_result
from .type_arguments import matched_operands, signature_of
from .type_terms import local_binding, matching_pairs, ungroup
from .typed_aliases import called_alias, dot_result
from .value_constraints import ascribed, branch_type
from .value_scope import ValueScope, complete_application, literal_receiver


def declared(
    scope: ValueScope, typ: list[Token], env: Exports, header: list[Token] | None = None
) -> Declaration:
    """Remember the types of nested fields, in their original lexical scope."""
    term = ungroup(typ)
    while inner := scope._identity(term, env):
        typ = inner
        term = ungroup(inner)
    decl = scope.typed_value(typ, env, header)
    if not typ or header or decl.witness or decl.components:
        return decl
    return _fields_of_type(scope, env, term, decl)


def _fields_of_type(
    scope: ValueScope, env: Exports, term: list[Token], decl: Declaration
) -> Declaration:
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
        decl,
        data_result=True,
        receiver_type="_root_." + owner,
        components=tuple(declared(scope, f, env) for f in fields[1:]),
    )


def _called_value(scope: ValueScope, env: Exports, call: Call, decl: Declaration) -> Declaration:
    if result := called_alias(scope, decl, call):
        return result
    # A local value of an unknown callable type may produce an unrelated
    # result. The variable's own namespace does not carry through the call.
    if decl is env.get(call.name) and decl.receiver_type and not decl.arity:
        return _UNKNOWN
    if (
        decl.receiver_type
        and not decl.witness
        and not decl.predicate
        and complete_application(decl.inputs, call.args, call.explicit)
    ):
        return replace(decl, arity=None, inputs=(), data_result=True)
    return decl


def _constructor(
    scope: ValueScope, env: Exports, call: Call, decl: Declaration, depth: int
) -> Declaration:
    name = call.name
    shadowed = first_component(name) in env
    sig = decl.type_arguments if shadowed else signature_of(name, decl)
    if not sig:
        return _called_value(scope, env, call, decl)
    if sig.direct_result:
        if not (pair := returned_call(sig, call)):
            return decl
        fn = subject(scope, env, pair[0], depth + 1)
        if not pair[1]:
            return fn
        application = Call(name, pair[1], False)
        if fn.result_element_inputs or fn.element_result:
            return transformed(scope, env, application, fn) or _UNKNOWN
        return _called_value(scope, env, application, fn)
    owner = CONSTRUCTORS.get(name.removeprefix("_root_."))
    if not owner or shadowed or scope._visible(name):
        return decl
    return _pack(scope, env, call, sig, owner, depth)


def _pack(
    scope: ValueScope, env: Exports, call: Call, sig: TypeArguments, owner: str, depth: int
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


def subject(scope: ValueScope, env: Exports, tokens: list[Token], depth: int = 0) -> Declaration:
    """Inspect the subject outside the branch. Do not consult the new binder yet."""
    if depth >= 24:
        return _UNKNOWN
    term, typ = annotated(tokens)
    if typ and not placeholder(typ):
        return constrained(scope, env, tokens, declared(scope, typ, env), depth)
    if not term:
        return _UNKNOWN
    return _value(scope, env, term, depth)


def constrained(
    scope: ValueScope, env: Exports, tokens: list[Token], written: Declaration, depth: int = 0
) -> Declaration:
    """Preserve a known receiver when an ascription only checks the value."""
    return ascribed(scope, env, tokens, written, lambda t: _value(scope, env, t, depth + 1))


def _local(scope: ValueScope, env: Exports, term: list[Token], depth: int) -> Declaration | None:
    """Read the selected subject under the names available at that exact position."""
    if len(term) < 2:
        return None
    if choices := list(alternatives(term)):
        values = []
        empty = set()
        for choice in choices:
            inner = env | introductions(choice, scope, env, depth)
            if owner := empty_owner(scope, inner, choice.result):
                empty.add(owner)
            else:
                values.append(subject(scope, inner, choice.result, depth))
        result = branch_type(scope, values) or common(values)
        return (
            result
            if not empty or empty == {result.receiver_type.removeprefix("_root_.")}
            else _UNKNOWN
        )
    return _bound_result(scope, env, term, depth)


def _bound_result(
    scope: ValueScope, env: Exports, term: list[Token], depth: int
) -> Declaration | None:
    if binding := local_binding(term):
        name, head, typ, rhs, body = binding
        if not name or head:
            return _UNKNOWN
        bound = (
            declared(scope, typ, env)
            if typ and not placeholder(typ)
            else subject(scope, env, rhs, depth)
        )
        if bound.deferred_projection == "fallback":
            bound = replace(bound, deferred_projection=None)
        return subject(scope, env | {name: bound}, body, depth)
    return _apply(scope, env, term, depth)


def _apply(scope: ValueScope, env: Exports, term: list[Token], depth: int) -> Declaration | None:
    if term[0].value != "(":
        return None
    if fn := applied_lambda(term, scope.notation.argument):
        params, body = fn
        inner = dict(env)
        for name, typ, value in params:
            inner[name] = (
                declared(scope, typ, inner)
                if typ and not placeholder(typ)
                else subject(scope, env, value, depth)
            )
        return subject(scope, inner, body, depth)
    return _annotated_call(scope, env, term) or _grouped_call(scope, env, term, depth)


def _grouped_call(
    scope: ValueScope, env: Exports, term: list[Token], depth: int
) -> Declaration | None:
    """A grouped application can already have supplied its optional parameters."""
    end = matching_pairs(term).get(0, len(term))
    if end + 1 >= len(term) or term[end + 1].value == ".":
        return None
    args = atoms(term[end + 1 :])
    if not args or not atomic_arguments(args):
        return None
    value = subject(scope, env, term[1:end], depth)
    call = Call("", args, False)
    if value.result_element_inputs or value.element_result:
        return transformed(scope, env, call, value)
    if value.inputs and value.receiver_type:
        return _called_value(scope, env, call, value)
    return None


def _annotated_call(scope: ValueScope, env: Exports, term: list[Token]) -> Declaration | None:
    if len(term) > 96 or not any(t.value == ":" for t in term):
        return None
    end = matching_pairs(term).get(0, len(term))
    if end + 1 >= len(term) or not (typ := annotated(term[: end + 1])[1]):
        return None
    args = atoms(term[end + 1 :])
    fn = declared(scope, typ, env)
    return (
        called_alias(scope, fn, Call("", args, False))
        if fn.inputs and atomic_arguments(args)
        else None
    )


def _product(scope: ValueScope, env: Exports, items: list[list[Token]], depth: int) -> Declaration:
    fields = [
        Declaration(False, receiver_type="_root_.Nat", data_result=True)
        if numeral(scope, x)
        else subject(scope, env, x, depth + 1)
        for x in items
    ]
    return _container("Prod", fields)


def _value(scope: ValueScope, env: Exports, term: list[Token], depth: int) -> Declaration:
    if bound := _local(scope, env, term, depth + 1):
        return bound
    if result := cons_value(scope, term, lambda part: subject(scope, env, part, depth + 1)):
        return result
    if result := projected(scope, env, term, depth):
        return result
    if scope.proof_alias(term, env) or proof_value(term, scope, env):
        return _PROOF
    if len(items := separate(term)) > 1:
        return _product(scope, env, items, depth)
    if result := operator_result(
        scope, env, term, lambda part: subject(scope, env, part, depth + 1)
    ):
        return result
    if data_result(term):
        return _DATA
    if (tactic := tactic_result(term)) and not tactic[0]:
        return subject(scope, env, tactic[1], depth + 1)
    if not (call := application(term)):
        return _UNKNOWN
    return _applied_value(scope, env, call, depth)


def _applied_value(scope: ValueScope, env: Exports, call: Call, depth: int) -> Declaration:
    decl = scope._head(call.name, env)
    if result := factory(scope, env, call, lambda t: subject(scope, env, t, depth + 1)):
        return result
    if result := transformed(
        scope, env, call, decl, resolve=lambda value: subject(scope, env, value, depth + 1)
    ):
        return result
    if given := identity_type(scope, env, call, False):
        return given
    if direct := dot_result(scope, env, call, decl):
        return direct
    if call.args:
        return _constructor(scope, env, call, decl, depth)
    # A value stored in a container is already evaluated. A bare name
    # fills its defaults, but @ keeps all the original positions.
    inputs = as_value(decl.inputs, call.explicit)
    return replace(decl, inputs=inputs) if inputs is not decl.inputs else decl


def _prefix(scope: ValueScope, env: Exports, term: list[Token], depth: int) -> Declaration | None:
    """In prefix syntax, require both a core accessor and its matching receiver."""
    offset = int(term[0].value == "@")
    if len(term) <= offset + 1 or term[offset].kind != "ident":
        return None
    name = canonical(term[offset].value)
    if "." not in name:
        return None
    call = Call(name, atoms(term[offset + 1 :]), bool(offset))
    return accessor(scope, env, call, lambda t: subject(scope, env, t, depth + 1))


def _arguments(section: list[Token]) -> list[list[Token]]:
    """A trailing lambda or tactic still occupies just one argument."""
    if any(t.value in {"fun", "λ", "by", "do"} for t in section[1:]) and (
        fn := application(section)
    ):
        return fn.args
    return atoms(section[1:])


def _suffix(scope: ValueScope, env: Exports, term: list[Token], depth: int) -> Declaration | None:
    """Resolve one dotted token, including any arguments to its last selector."""
    name = canonical(term[0].value)
    base = first_component(name)
    if base == name:
        return None
    value = env.get(base)
    if not value and (
        not (value := scope._find(base, None))
        or not (value.components or value.value_shape)
        or scope._find(name, None)
    ):
        return None
    if core_value(scope, value).receiver_type.removeprefix("_root_.") not in _FIELDS:
        return None
    item = select(
        scope,
        env,
        value,
        list(components(name[len(base) + 1 :])),
        _arguments(term),
        lambda t: subject(scope, env, t, depth + 1),
    )
    return None if item is _UNKNOWN else item


def _indexed(
    scope: ValueScope, env: Exports, term: list[Token], pairs: dict[int, int], depth: int
) -> Declaration | None:
    first = opener(term)
    end = pairs.get(first, first) + 1
    if end < len(term) and (term[end].value != "[" or end not in pairs):
        return None
    if term[first].value == "[" and first in pairs:
        literal = literal_receiver(scope, term[:end])
        if not literal:
            return None
        item = separate(term[first + 1 : end - 1])[0]
        member = subject(scope, env, item, depth + 1)
        value = _container(literal.receiver_type.removeprefix("_root_."), [member])
        if end == len(term):
            return value
    elif end < len(term):
        value = subject(scope, env, term[:end], depth + 1)
    else:
        return None
    value = core_value(scope, value)
    if value.receiver_type.removeprefix("_root_.") not in {"List", "Array", "Vector", "Subarray"}:
        return None
    return _after_index(scope, value, term[pairs[end] + 1 :])


def _after_index(scope: ValueScope, owner: Declaration, rest: list[Token]) -> Declaration | None:
    """In xs[i]! n the marker selects the element and n applies to that result."""
    marker = rest[0].value if rest and rest[0].value in {"!", "?"} else ""
    args = atoms(rest[1:] if marker else rest)
    return after_select(scope, _sequence(owner, marker), args)


def _receiver_end(term: list[Token], pairs: dict[int, int]) -> int:
    """An index or its optional marker belongs to the receiver of the next dot."""
    first = opener(term)
    end = pairs.get(first, first) + 1
    if end < len(term) and term[end].value == "[" and end in pairs:
        end = pairs[end] + 1
        if end < len(term) and term[end].value in {"!", "?"}:
            end += 1
    return end


def projected(
    scope: ValueScope, env: Exports, term: list[Token], depth: int = 0
) -> Declaration | None:
    """Follow a complete projection, keeping mixed proof and value fields separate."""
    if not term or depth >= 24:
        return None
    if len(term) == 1:
        return _suffix(scope, env, term, depth) if "." in term[0].value else None
    pairs = matching_pairs(term)
    if any(t.value == "[" for t in term) and (result := _indexed(scope, env, term, pairs, depth)):
        return result
    if pipe := piped_method(scope, term, pairs):
        return _chain(scope, env, term[:pipe] + term[pipe + 1 :], pipe, depth)
    end = _receiver_end(term, pairs)
    if end + 1 < len(term) and term[end].value == ".":
        return _chain(scope, env, term, end, depth)
    return _suffix(scope, env, term, depth) or _prefix(scope, env, term, depth)


def _chain(
    scope: ValueScope, env: Exports, term: list[Token], end: int, depth: int
) -> Declaration | None:
    """Do not apply a selector to the head of a larger expression."""
    value = subject(scope, env, term[:end], depth + 1)
    fields = []
    while end + 1 < len(term) and term[end].value == ".":
        fields.extend(components(canonical(term[end + 1].value)))
        end += 2
    return select(
        scope,
        env,
        value,
        fields,
        _arguments(term[end - 1 :]),
        lambda t: subject(scope, env, t, depth + 1),
    )


def _subjects(arm: Arm, scope: ValueScope, env: Exports, depth: int) -> list[Declaration]:
    inputs = []
    for i, item in enumerate(arm.subjects):
        typ = arm.annotations[i] if i < len(arm.annotations) else []
        inputs.append(
            declared(scope, typ, env)
            if typ and not placeholder(typ)
            else subject(scope, env, item, depth)
        )
    return inputs


def introductions(arm: Arm, scope: ValueScope, env: Exports, depth: int = 0) -> Exports:
    """Grouped alternatives must agree on any name used by their common result."""
    inputs = _subjects(arm, scope, env, depth)
    proof = {canonical(t.value): _PROOF for t in arm.equations}
    rows = []
    for patterns in arm.alternatives:
        bound: Exports = {}
        for i, pattern in enumerate(patterns):
            _introduce(pattern, inputs[i] if i < len(inputs) else _UNKNOWN, bound)
        rows.append(bound)
    for name in {name for row in rows for name in row}:
        values = [row.get(name, _UNKNOWN) for row in rows]
        proof[name] = common(values)
    return proof

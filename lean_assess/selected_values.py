"""Select a field or element and preserve the type until its own arguments arrive."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from .application_terms import Call, atomic_arguments, operands, outer_pipes
from .case_fields import _FIELDS, _UNKNOWN, _container, _element, _field, _sequence
from .case_terms import separate
from .collection_types import transformed
from .library import LIBRARY
from .mapped_calls import apply_inputs
from .mapped_wrappers import available
from .model import Token
from .names import Arity, Declaration, Exports, Shape, member_owners
from .operand_types import Application, layouts, match_layout
from .sequence_literals import index_at, index_base, indices, opener
from .type_arguments import matched_operands, signature_of
from .type_terms import CONTAINERS, ungroup
from .typed_aliases import called_alias, method_value
from .value_constraints import explicit_alias, related
from .value_scope import ValueScope, complete_application, literal_receiver

Reader = Callable[[list[Token]], Declaration]
INDEXERS = {"getElem": "", "getElem!": "!", "getElem?": "?"}


def core_value(scope: ValueScope, value: Declaration) -> Declaration:
    """Look through a collection abbreviation only when reading a core operation."""
    if not value.receiver_type or value.receiver_type.removeprefix("_root_.") in CONTAINERS:
        return value
    for target in member_owners(scope._find, value.receiver_type):
        if target.removeprefix("_root_.") in CONTAINERS | {"Prod"}:
            return replace(value, receiver_type=target)
    return value


def after_select(
    scope: ValueScope, field: Declaration, rest: list[list[Token]]
) -> Declaration | None:
    """In xs.head h n, h belongs to head and n belongs to the function it returned."""
    if not rest:
        return field
    if field.inputs and atomic_arguments(rest):
        return called_alias(scope, field, Call("", rest, False))
    return None


def _element_layout(scope: ValueScope, field: Declaration) -> tuple[Declaration, Shape | None]:
    """Keep an inline product's component types as well as its callable getter."""
    if field.inputs:
        return field, None
    layout = field.value_shape
    if layout and layout.product and not field.receiver_type:
        field = replace(field, receiver_type="_root_.Prod")
    if not layout and field.receiver_type:
        layout = scope._head(field.receiver_type, None).shape
    return field, layout


def _pending(
    scope: ValueScope, name: str, field: Declaration, missing: list[int]
) -> Declaration | None:
    """A grouped or saved getter may receive its nonempty proof or index later."""
    fn = LIBRARY.declarations.get(name)
    field, layout = _element_layout(scope, field)
    if not field.inputs and not field.receiver_type and field.deferred_projection != "constructor":
        return None
    if not fn or not fn.inputs or max(missing) >= len(fn.inputs):
        return None
    # Only an input with the getter's own result type takes the element
    # layout. An earlier index or nonempty proof keeps its original role.
    sig = layouts()[name]
    before = tuple(
        replace(
            fn.inputs[i],
            implicit=False,
            receiver=False,
            shape=layout if sig.slots[i].typ == sig.result else fn.inputs[i].shape,
            element_default=bool(field.deferred_projection and sig.slots[i].typ == sig.result),
        )
        for i in missing
    )
    return replace(field, inputs=before + field.inputs, arity=Arity(len(before), len(before)))


def _record_default(scope: ValueScope, field: Declaration, given: Declaration) -> Declaration:
    if given.predicate or given.arity and given.arity.total:
        return field
    if scope._head(given.receiver_type, None).shape:
        return replace(given, data_result=True, deferred_projection="fallback")
    return field


def _default(
    scope: ValueScope, field: Declaration, value: list[Token], resolve: Reader
) -> Declaration:
    """A getter's fallback can fix a delayed choice between interchangeable element types."""
    term = ungroup(value)
    if not term or term[0].value == "by":
        return field
    given = resolve(value)
    if not given.receiver_type or given.witness or given.inputs != field.inputs:
        return field
    if field.deferred_projection == "constructor":
        # The anonymous record has no independent namespace. A known
        # record default can supply it, just as an annotation would.
        return _record_default(scope, field, given)
    if (
        not field.inputs
        and field.receiver_type != given.receiver_type
        and not related(scope, field.receiver_type, given.receiver_type)
    ):
        return field
    return replace(given, deferred_projection=given.deferred_projection or "fallback")


def _fallback(
    scope: ValueScope, name: str, args: Application, field: Declaration, resolve: Reader | None
) -> Declaration:
    if not resolve or not field.deferred_projection:
        return field
    target = layouts()[name].result
    for arg in args.values:
        if not arg.implicit and arg.typ == target:
            return _default(scope, field, arg.term, resolve)
    return field


def finish_selection(
    scope: ValueScope, getter: Declaration, call: Call, resolve: Reader
) -> Declaration | None:
    """Complete a saved or parenthesized lookup before supplying the returned function."""
    if not getter.deferred_projection or not getter.arity:
        return None
    count = getter.arity.total
    slots, rest = getter.inputs[:count], getter.inputs[count:]
    args = call.args[:count]
    if not complete_application(slots, args, call.explicit):
        return None
    for slot, term in matched_operands(slots, args, call.explicit):
        if slot.element_default:
            field = replace(getter, arity=None, inputs=rest)
            selected = _default(scope, field, term, resolve)
            return after_select(scope, selected, call.args[count:])
    return None


def _partial(
    scope: ValueScope, decl: Declaration, call: Call, resolve: Reader
) -> Declaration | None:
    """Bind a saved getter's earlier inputs without losing its fallback layout."""
    if not decl.data_result or not decl.arity or not 0 < len(call.args) < decl.arity.required:
        return None
    count = decl.arity.total
    slots = decl.inputs[:count]
    if len(slots) != count or any(p.implicit or p.defaulted for p in slots):
        return None
    before = apply_inputs(slots, call)
    if len(before) + len(call.args) != count:
        return None
    # Named arguments can supply the fallback before the index.
    field = replace(decl, inputs=decl.inputs[count:], arity=None)
    for slot, term in matched_operands(slots, call.args, call.explicit):
        if slot.element_default:
            field = _default(scope, field, term, resolve)
    return replace(field, inputs=before + field.inputs, arity=decl.arity.applied(len(call.args)))


def _complete(decl: Declaration, call: Call) -> bool:
    """A local where helper can have a known result layout and only an argument count."""
    if decl.inputs:
        return complete_application(decl.inputs, call.args, call.explicit)
    return bool(
        decl.arity
        and decl.arity.total
        and decl.value_shape
        and not call.explicit
        and decl.arity.accepts(len(call.args))
        and atomic_arguments(call.args)
    )


def apply_value(
    scope: ValueScope, env: Exports, call: Call, decl: Declaration, resolve: Reader
) -> Declaration:
    if decl.deferred_projection and (value := finish_selection(scope, decl, call, resolve)):
        return value
    if reduced := _partial(scope, decl, call, resolve):
        return reduced
    if result := called_alias(scope, decl, call):
        return result
    # A local value of an unknown callable type may produce an unrelated
    # result. The variable's own namespace does not carry through the call.
    if decl is env.get(call.name) and decl.receiver_type and not decl.arity:
        return _UNKNOWN
    if decl.receiver_type and not decl.witness and not decl.predicate and _complete(decl, call):
        return replace(decl, arity=None, inputs=(), data_result=True)
    return decl


def _element_result(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    name: str,
    args: Application,
    resolve: Reader | None,
) -> Declaration | None:
    if written := explicit_alias(scope, env, args.result_type(layouts()[name])):
        value = replace(value, components=(written,))
    field = _field(value, name.rpartition(".")[2])
    selected = _fallback(scope, name, args, field, resolve)
    if args.missing:
        return None if args.rest else _pending(scope, name, selected, args.missing)
    return after_select(scope, selected, args.rest)


def _plain_field(scope: ValueScope, call: Call, resolve: Reader) -> Declaration | None:
    """Products and lifts do not need a collection signature."""
    owner, _, field = call.name.rpartition(".")
    if sig := signature_of(call.name, None):
        pairs = list(matched_operands(sig.slots, call.args, call.explicit))
        supplied = [value for slot, value in pairs if not slot.implicit]
        if len(supplied) != 1:
            return None
        token, rest = supplied[0], call.args[len(pairs) :]
    elif len(call.args) == 1:
        token, rest = call.args[0], []
    else:
        return None
    receiver = core_value(scope, resolve(token))
    if receiver.receiver_type.removeprefix("_root_.") != owner:
        return None
    return after_select(scope, _field(receiver, field), rest)


def _projected_field(
    scope: ValueScope, env: Exports, call: Call, key: str, resolve: Reader
) -> Declaration | None:
    """An explicitly typed product projection can name the resulting callable."""
    if key.startswith("Prod.") and (signature := layouts().get(key)):
        match = match_layout(signature, call, None)
        if (
            match
            and not match.missing
            and (given := explicit_alias(scope, env, match.result_type(signature)))
        ):
            return after_select(scope, given, match.rest)
    return _plain_field(scope, call._replace(name=key), resolve)


def _indexed_item(scope: ValueScope, value: Declaration, marker: str) -> Declaration | None:
    """A checked index and its getElem expansion select the same element."""
    value = core_value(scope, value)
    if value.receiver_type.removeprefix("_root_.") not in {"List", "Array", "Vector", "Subarray"}:
        return None
    return _sequence(value, marker)


def _index_call(
    scope: ValueScope, env: Exports, call: Call, marker: str, resolve: Reader
) -> Declaration | None:
    """Use the recorded GetElem positions, including labelled and explicit type arguments."""
    if not available(scope, env, call.name) or scope.competing("instance GetElem"):
        return None
    if not (sig := signature_of(call.name, None)):
        return None
    args = list(matched_operands(sig.slots, call.args, call.explicit))
    given = [term for slot, term in args if not slot.implicit]
    if len(given) != (2 if marker else 3) or len(args) != len(call.args):
        return None
    value = resolve(given[0])
    for slot, term in args:
        if slot.name == "elem" and (item := explicit_alias(scope, env, term)):
            value = replace(value, components=(item,))
    return _indexed_item(scope, value, marker)


def _receiver(key: str, args: Application) -> list[Token]:
    """The first explicit input to each of these getters is its receiver."""
    slots = layouts()[key].slots
    slot = next(i for i, entry in enumerate(slots) if not entry.implicit)
    return next((a.term for a in args.values if a.position == slot), [])


def accessor(scope: ValueScope, env: Exports, call: Call, resolve: Reader) -> Declaration | None:
    """Recognize the exact core accessor in prefix notation, including @ applications."""
    key = call.name.removeprefix("_root_.")
    owner, _, field = key.rpartition(".")
    if field in INDEXERS and owner in {"", "GetElem", "GetElem?"}:
        return _index_call(scope, env, call, INDEXERS[field], resolve)
    if field not in _FIELDS.get(owner, ()) or not available(scope, env, call.name):
        return None
    if not _element(owner, field):
        return _projected_field(scope, env, call, key, resolve)
    sig = layouts()[key]
    if not (args := match_layout(sig, call, None)):
        return None
    if not (token := _receiver(key, args)):
        return None
    receiver = core_value(scope, resolve(token))
    if receiver.receiver_type.removeprefix("_root_.") != owner:
        return None
    return _element_result(scope, env, receiver, key, args, resolve)


def select(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    fields: list[str],
    arguments: list[list[Token]],
    resolve: Reader | None = None,
) -> Declaration | None:
    """An ordinary dotted chain and an explicitly grouped one take the same path."""
    if not fields or len(fields) > 24:
        return None
    for label in fields[:-1]:
        result = _last(scope, env, value, label, [])
        if not result or result is _UNKNOWN or result.arity and result.arity.required:
            return None
        value = result
    return _last(scope, env, value, fields[-1], arguments, resolve)


def _last(
    scope: ValueScope,
    env: Exports,
    value: Declaration,
    path: str,
    arguments: list[list[Token]],
    resolve: Reader | None = None,
) -> Declaration | None:
    if value.receiver_type:
        method = scope._project(value, path)
        call = Call(path, arguments, False)
        if (value.components or method.result_element_inputs) and (
            item := transformed(scope, env, call, method, value)
        ):
            return item
        if result := method_value(scope, method, call):
            return result
    receiver = core_value(scope, value)
    owner = receiver.receiver_type.removeprefix("_root_.")
    if _element(owner, path):
        key = owner + "." + path
        args = match_layout(layouts()[key], Call(key, arguments, False), [])
        return _element_result(scope, env, receiver, key, args, resolve) if args else None
    return after_select(scope, _field(receiver, path), arguments)


def indexed(
    scope: ValueScope, term: list[Token], pairs: dict[int, int], resolve: Reader
) -> Declaration | None:
    first = opener(term)
    start = pairs.get(first, first) + 1
    end = index_base(term, pairs, start)
    if end < len(term) and not index_at(term, pairs, end):
        return None
    if end == start and term[first].value == "[" and first in pairs:
        literal = literal_receiver(scope, term[:end])
        if not literal:
            return None
        item = separate(term[first + 1 : end - 1])[0]
        member = resolve(item)
        value = _container(literal.receiver_type.removeprefix("_root_."), [member])
        if end == len(term):
            return value
    elif end < len(term):
        value = resolve(term[:end])
    else:
        return None
    return _after_indices(scope, value, term, pairs, end)


def _after_indices(
    scope: ValueScope, value: Declaration, term: list[Token], pairs: dict[int, int], end: int
) -> Declaration | None:
    """In xs[i]![j] n only n is an argument to the selected element."""
    for stop, marker in indices(term, pairs, end):
        end = stop
        if not (item := _indexed_item(scope, value, marker)):
            return None
        value = item
    return after_select(scope, value, operands(term[end:]))


def piped_getter(
    scope: ValueScope, env: Exports, term: list[Token], pairs: dict[int, int], resolve: Reader
) -> Declaration | None:
    """Read the lookup before the pipe supplies the final operand in either order."""
    if not any(t.value in {"|>", "<|", "$"} for t in term):
        return None
    index, reverse = outer_pipes(term, pairs)
    if 0 < reverse < len(term) - 1:
        target, arg = term[:reverse], term[reverse + 1 :]
        index = reverse
    elif 0 < index < len(term) - 1 and reverse == len(term) and term[index + 1].value != ".":
        target, arg = term[index + 1 :], term[:index]
    else:
        return None
    if scope.notation.defines(term[index].value) or scope.notation.defines("|"):
        return None
    getter = resolve(target)
    if not getter.data_result or not getter.inputs or not getter.arity:
        return None
    return apply_value(scope, env, Call("", [arg], False), getter, resolve)

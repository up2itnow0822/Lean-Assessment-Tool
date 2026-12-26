"""Identify the supplied receiver of a container method inside a type."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import replace
from itertools import islice
from typing import NamedTuple

from .application_terms import application, application_groups
from .case_terms import separate
from .case_values import projected, subject
from .collection_types import method_owner
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, components, first_component, parent_name
from .library import LIBRARY
from .mapped_wrappers import piped_method
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters
from .prop_types import PropNames
from .selected_values import select
from .sequence_literals import index_at, indices, opener
from .type_arguments import signature_of
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import complete_application, literal_receiver

# The fallback is the last input and has the same type as the result.
# Identify the parameter itself so an unrelated method with the same name
# never supplies a guess. Dot notation retains it when removing the receiver.
_FALLBACKS = tuple(
    LIBRARY.declarations[name].inputs[-1]
    for name in (
        "Option.getD",
        "List.getD",
        "List.headD",
        "List.getLastD",
        "Array.getD",
        "Vector.getD",
        "Subarray.getD",
    )
)


_LOOKUPS = _FALLBACKS + tuple(
    LIBRARY.declarations[name].inputs[-1]
    for name in (
        "List.head",
        "List.get",
        "List.getLast",
        "Array.back",
        "Option.get",
        "Vector.get",
        "Vector.head",
        "Vector.back",
        "GetElem.getElem",
    )
)
# For Vector.head/back the receiver is the final explicit argument. The
# last remaining implicit proof identifies the method after dot notation.
_VECTOR = tuple(LIBRARY.declarations["Vector." + name].inputs[-2] for name in ("head", "back"))
# The instance method has no dot receiver. Its first explicit input is the collection.
_INDEXED = LIBRARY.declarations["GetElem.getElem"].inputs[-3]


def lookup_slots(slots: Parameters) -> bool:
    return bool(slots) and any(slots[-1] is key for key in _LOOKUPS + _VECTOR)


_RESULT_SLOTS = frozenset(map(id, _LOOKUPS + _VECTOR))


def selected_function(slots: Parameters) -> bool:
    """The method's last input is now followed by the selected function's inputs."""
    return any(id(p) in _RESULT_SLOTS for p in slots[:-1])


class Receiver(NamedTuple):
    """A written receiver expression or its declaration from dot notation."""

    term: list[Token]
    owner: Declaration | None = None

    def declaration(self, scope: PropNames, env: Exports) -> Declaration | None:
        if self.owner or not self.term:
            return self.owner
        term = ungroup(self.term)
        if (
            len(term) == 1
            and (prefix := parent_name(canonical(term[0].value)))
            and prefix in env
            and not scope._head(canonical(term[0].value), env).result_element_inputs
        ):
            return env[prefix]
        # Keep the complete (value : type) group, including its parentheses.
        return subject(scope, env, self.term)


def receiver_for(
    scope: PropNames, env: Exports, name: str, slots: Parameters, term: list[Token]
) -> Receiver:
    if any(p.receiver for p in slots):
        return Receiver([])
    parent = parent_name(name) if name else ""
    owner = scope._head(parent, env) if parent else None
    return Receiver(term, owner)


def _element(
    scope: PropNames,
    env: Exports,
    receiver: Receiver,
    resolve: Callable[[list[Token]], Parameters],
) -> Parameters:
    term = ungroup(receiver.term)
    if term and literal_receiver(scope, term):
        start = opener(term) + 1
        # Every element of a list, array or vector has the same type.
        for item in separate(term[start:-1]):
            if inputs := resolve(item):
                return inputs
        return ()
    owner = receiver.declaration(scope, env)
    return owner.components[0].inputs if owner and owner.components else ()


def selected_inputs(
    scope: PropNames,
    env: Exports,
    slots: Parameters,
    matched: Iterable[tuple[Parameter, list[Token]]],
    receiver: Receiver,
    resolve: Callable[[list[Token]], Parameters],
) -> Parameters:
    """A fallback has the element type. A nonempty lookup takes a proof instead."""
    fallback: list[Token] = []
    for slot, arg in matched:
        if slot.receiver or slot is _INDEXED:
            receiver = Receiver(arg)
        if slot is slots[-1] and any(slot is key for key in _FALLBACKS):
            fallback = arg
    # Lean derives the names of a returned function's binders from the
    # collection element, even when the fallback uses different names.
    primary = _element(scope, env, receiver, resolve)
    if not fallback or (primary and all(p.proof is not None for p in primary)):
        return primary
    return resolve(fallback) or primary


# The element of Option is in Type. Proofs inside the element still
# get their own, more specific argument roles.
def container_parameters(
    scope: PropNames, env: Exports, name: str, decl: Declaration
) -> Parameters:
    if name.removeprefix("_root_.") not in {"some", "Option.some"}:
        return ()
    if first_component(name) in env or scope._find(name, None):
        return ()
    sig = signature_of(name, decl)
    if not sig:
        return ()
    return tuple(Parameter(p.name, False, p.implicit, defaulted=False) for p in sig.slots)


class Access(NamedTuple):
    receiver: Receiver
    slots: Parameters
    args: list[list[Token]]


def named_projection(token: Token) -> bool:
    """The lexer keeps a name like pair.fst.bill together, including quoted fields."""
    if token.kind != "ident" or "." not in token.value:
        return False
    name = canonical(token.value)
    return (".fst" in name or ".snd" in name) and any(
        part in {"fst", "snd"} for part in components(name)
    )


def _selection_end(tokens: list[Token], pairs: dict[int, int], end: int) -> int:
    """Indices and product fields can alternate. Each bound belongs to its own index."""
    limit = min(len(tokens), end + DOMAIN_LIMIT)
    while end < limit:
        if index_at(tokens, pairs, end):
            for stop, _ in indices(tokens, pairs, end):
                if stop > limit:
                    return stop
                end = stop
        if end + 1 >= limit or tokens[end].value != "." or tokens[end - 1].end != tokens[end].start:
            break
        if first_component(canonical(tokens[end + 1].value)) not in {"1", "2", "fst", "snd"}:
            break
        end += 2
    return end


def indirect_head(tokens: list[Token], start: int, pairs: dict[int, int]) -> tuple[int, int] | None:
    """Keep an adjacent index or a zero-argument projection with its value.

    The first boundary ends the receiver. The second includes the method
    consuming it. A direct index already yields the selected function.
    """
    first = opener(tokens, start)
    base = pairs.get(first, first) + 1
    end = _selection_end(tokens, pairs, base)
    if end >= len(tokens) or end - start > DOMAIN_LIMIT:
        return None
    if (
        end + 1 < len(tokens)
        and tokens[end].value == "."
        and tokens[end + 1].value in {"head?", "getLast?", "back?"}
    ):
        end += 2
    if access := _option_method(tokens, end):
        return access
    if end > base or named_projection(tokens[first]):
        # A method on a selected function has its own inputs. Never count
        # the dot and method name as operands of the function.
        if (
            end < len(tokens)
            and tokens[end].value == "."
            and tokens[end - 1].end == tokens[end].start
        ):
            return None
        return end, end
    return None


def _option_method(tokens: list[Token], end: int) -> tuple[int, int] | None:
    dot = end + int(end < len(tokens) and tokens[end].value == "|>")
    if (
        dot + 1 < len(tokens)
        and tokens[dot].value == "."
        and tokens[dot + 1].value in {"get", "getD"}
    ):
        return end, dot + 2
    return None


def indirect_inputs(
    scope: PropNames, env: Exports, receiver: list[Token], field: str
) -> Parameters:
    """Read the element only when the selected value has a recorded function type."""
    if not field:
        if slots := _dotted_lookup(scope, env, receiver):
            return slots
        item = projected(scope, env, receiver)
        return item.inputs if item and not item.witness else ()
    owner = subject(scope, env, receiver)
    if not owner.components or owner.receiver_type.removeprefix("_root_.") != "Option":
        return ()
    slots = scope.method(owner, field)
    if not lookup_slots(slots):
        return ()
    return slots + owner.components[0].inputs if owner.components[0].inputs else ()


def _dotted_lookup(scope: PropNames, env: Exports, receiver: list[Token]) -> Parameters:
    """In pair.fst.back h, h can fill a default that a bare pair.fst.back omits."""
    last = receiver[-1]
    if last.kind != "ident" or "." not in last.value:
        return ()
    name = canonical(last.value)
    path = parent_name(name)
    if not path or (label := name[len(path) + 1 :]) in {"fst", "snd"}:
        return ()
    before = [*receiver[:-1], replace(last, value=path)]
    owner = projected(scope, env, before)
    if not owner or not owner.components or owner.witness:
        return ()
    slots = scope.method(owner, label)
    if not lookup_slots(slots):
        return ()
    return slots + owner.components[0].inputs


def _indirect_access(
    scope: PropNames, env: Exports, term: list[Token], pairs: dict[int, int]
) -> Access | None:
    if bounds := indirect_head(term, 0, pairs):
        stop, after = bounds
        member = term[after - 1].value if after > stop else ""
        if stop < len(term) and (inputs := indirect_inputs(scope, env, term[:stop], member)):
            call = term[after - 1 :]
            groups = group_indices(call, matching_pairs(call), 0, len(call))
            return Access(
                Receiver(term[:stop]),
                inputs,
                application_groups(call, groups)[1:],
            )
    return None


def container_call(
    scope: PropNames,
    env: Exports,
    term: list[Token],
    receivers: dict[int, Declaration] | None = None,
) -> Access | None:
    """A grouped or piped receiver occupies one position even in a partial call."""
    if not term or not (named_projection(term[0]) or any(t.value in {".", "["} for t in term)):
        return None
    pairs = matching_pairs(term)
    if access := _indirect_access(scope, env, term, pairs):
        return access
    return _direct_access(scope, env, term, pairs, receivers=receivers)


# Dot notation removes a receiver but keeps the other formal parameters.
# Use only identities from the pinned library, never a project method's spelling.
_UPDATES = {
    id(param): d.updated_type
    for d in LIBRARY.declarations.values()
    if d.updated_type in {"_root_.Option", "_root_.Array", "_root_.List"}
    for param in d.inputs
}


def _updated(
    scope: PropNames, env: Exports, receiver: list[Token], depth: int
) -> Declaration | None:
    if not 2 <= len(receiver) <= 512 or depth >= 6:
        return None
    inner = ungroup(receiver)
    if call := application(inner):
        slots = scope.call(call.name, env)
        args = call.args
        explicit = call.explicit
    elif access := _direct_access(scope, env, inner, matching_pairs(inner), depth + 1):
        slots, args, explicit = access.slots, access.args, False
    else:
        return None
    if (
        slots
        and (kind := _UPDATES.get(id(slots[0])))
        and complete_application(slots, args, explicit)
    ):
        return Declaration(False, receiver_type=kind)
    return None


def _result_owner(scope: PropNames, env: Exports, value: list[Token], depth: int) -> Declaration:
    owner = literal_receiver(scope, value) or subject(scope, env, value)
    if owner.receiver_type or owner.witness:
        return owner
    return _updated(scope, env, value, depth) or owner


def method_signature(
    scope: PropNames, owner: Declaration, path: str
) -> tuple[Declaration, Parameters]:
    """The first selector in (x).fst.f or x |>.snd.f belongs to the product."""
    prefix = parent_name(path)
    if prefix and first_component(prefix) in {"fst", "snd"}:
        fields = list(islice(components(prefix), 25))
        selected = select(scope, {}, owner, fields, [])
        if selected and not selected.witness and not (selected.arity and selected.arity.required):
            return selected, scope.method(selected, path[len(prefix) + 1 :])
    return method_owner(scope, owner, path), scope.method(owner, path)


def _selector(
    scope: PropNames, term: list[Token], pairs: dict[int, int]
) -> tuple[int, str, list[Token]] | None:
    # In a pipeline each new method acts on the entire previous
    # result. Its callback cannot reuse the first stage's input type.
    if pipe := piped_method(scope, term, pairs):
        dot = pipe + 1
    else:
        first = opener(term)
        start = _selection_end(term, pairs, pairs.get(first, first) + 1)
        outer = group_indices(term, pairs, start, len(term))
        dot = next(
            (
                i
                for i in outer
                if term[i].value == "." and i + 1 < len(term) and term[i + 1].kind == "ident"
            ),
            None,
        )
    if not dot or dot + 1 >= len(term):
        return None
    field = canonical(term[dot + 1].value)
    if not scope.may_have_inputs(field):
        return None
    value = term[: dot - int(term[dot - 1].value == "|>")]
    if not value:
        return None
    return dot, field, value


def _direct_access(
    scope: PropNames,
    env: Exports,
    term: list[Token],
    pairs: dict[int, int],
    depth: int = 0,
    receivers: dict[int, Declaration] | None = None,
) -> Access | None:
    selected = _selector(scope, term, pairs)
    if not selected:
        return None
    dot, field, value = selected
    owner = _result_owner(scope, env, value, depth)
    source, slots = method_signature(scope, owner, field)
    if owner.witness or not slots:
        return None
    if receivers is not None:
        # Keep the receiver at the dot. Its expression may also call
        # other methods and have a different meaning in an outer scope.
        receivers[term[dot].start] = owner
    call = term[dot + 1 :]
    args = application_groups(call, group_indices(call, matching_pairs(call), 0, len(call)))
    return Access(Receiver(value, source if source.components else None), slots, args[1:])

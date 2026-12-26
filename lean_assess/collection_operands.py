"""Associate a known collection result with its actual operands and callback bodies."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from functools import cache
from typing import NamedTuple

from .application_terms import (
    Call,
    application,
    placeholder,
    spine,
)
from .case_terms import separate
from .case_values import subject
from .constructor_types import input_shape
from .identifiers import canonical, first_component
from .input_roles import lambda_binders
from .mapped_wrappers import available, standard, unwrapped
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .operand_types import (
    Operand,
    Pattern,
    Signature,
    bind,
    layouts,
    match_layout,
    operands,
    pair_layout,
    substitute,
)
from .prop_types import PropNames
from .record_bindings import binding_source, identity_input, named, unary_input
from .record_calls import Input, staged_call, staged_inputs
from .signature_terms import annotated
from .specialization import callback_parts
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import literal_receiver


class Applied(NamedTuple):
    call: Call
    receiver: list[Token] | None = None


UNKNOWN = Shape((), constructor=None)


@cache
def _members() -> set[str]:
    return {name.rpartition(".")[2] for name in layouts()}


def _operator(scope: PropNames, word: str, owner: str) -> str:
    if scope.operator_override(word):
        return ""
    if word == "::":
        return "List.cons" if owner == "List" else ""
    if scope.competing("instance HAppend"):
        return ""
    return owner + ".append"


def _binary(
    scope: PropNames, term: list[Token], outer: list[int], expected: Shape
) -> Applied | None:
    """Split only ordinary append and cons. A notation declaration owns its own terms."""
    if not expected.sequence:
        return None
    owner = expected.sequence[0]
    for pos in outer:
        word = term[pos].value
        if word in {"fun", "λ", "by", "|>", "<|", "$", "then", "else", "match", "let", "=>"}:
            return None
        if word not in {"::", "++"} or pos == 0:
            continue
        name = _operator(scope, word, owner)
        if name and pos + 1 < len(term):
            return Applied(Call(name, [term[:pos], term[pos + 1 :]], False))
        return None
    return None


def _method(scope: PropNames, env: Exports, fn: Call, receiver: list[Token]) -> Applied | None:
    if fn.explicit or fn.name not in _members() or not receiver:
        return None
    value = literal_receiver(scope, receiver) or subject(scope, env, receiver)
    owner = value.receiver_type.removeprefix("_root_.")
    if owner and owner not in {"List", "Array", "Vector", "Option", "Prod"}:
        # A collection abbreviation can still introduce its own unrelated methods.
        if scope._find(value.receiver_type + "." + fn.name, None):
            return None
        shape = scope._head(value.receiver_type, None).shape
        if shape and shape.sequence:
            owner = shape.sequence[0]
    name = owner + "." + fn.name
    if name not in layouts() or not available(scope, env, "_root_." + name):
        return None
    return Applied(Call(name, fn.args, False), receiver)


def _head_token(scope: PropNames, term: list[Token], name: str) -> Token | None:
    """Preserve the actual callee position when the receiver was piped in."""
    if canonical(term[0].value) == name:
        return term[0]
    if (
        not scope.operator_override("|>")
        and (parts := spine(term))
        and canonical(parts[0][0].value) == name
    ):
        return parts[0][0]
    return None


def _prefix(scope: PropNames, env: Exports, term: list[Token]) -> Applied | None:
    if not (fn := application(term)):
        return None
    name = fn.name.removeprefix("_root_.")
    standard = (
        scope.operation(fn.name, env) == "id" if name == "id" else available(scope, env, fn.name)
    )
    if name in layouts() and standard:
        return Applied(Call(name, fn.args, fn.explicit))
    first, _, field = fn.name.rpartition(".")
    if first and not fn.explicit:
        if scope._find(fn.name, None) and first_component(first) not in env:
            return None
        if not (head := _head_token(scope, term, fn.name)):
            return None
        return _method(scope, env, Call(field, fn.args, False), [replace(head, value=first)])
    return None


def _dot(scope: PropNames, env: Exports, term: list[Token], i: int, shape: Shape) -> Applied | None:
    if not (call := application(term[i + 1 :])):
        return None
    if i == 0:
        owner = shape.sequence[0] if shape.sequence else "Prod" if shape.product else ""
        key = owner + "." + call.name
        if key in layouts() and available(scope, env, "_root_." + key):
            return Applied(Call(key, call.args, False))
        return None
    if "." in call.name and canonical(term[i + 1].value) == call.name:
        first, _, last = call.name.rpartition(".")
        prefix = term[: i + 1] + [replace(term[i + 1], value=first)]
        return _method(scope, env, call._replace(name=last), prefix)
    return _method(scope, env, call, term[: i - int(term[i - 1].value == "|>")])


def _operator_type(scope: PropNames, env: Exports, term: list[Token], outer: list[int]) -> Shape:
    for i in outer:
        if term[i].value == "::":
            return Shape((), constructor=None, sequence=("List", ""))
        if i > 0 and term[i].value == "++":
            left = term[:i]
            value = literal_receiver(scope, left) or subject(scope, env, left)
            name = value.receiver_type.removeprefix("_root_.")
            if name in {"List", "Array", "Vector"}:
                return Shape((), constructor=None, sequence=(name, ""))
            break
    return UNKNOWN


def _standalone(term: list[Token]) -> bool:
    if not term or term[0].value in {"let", "have", "fun", "λ", "if", "bif", "match", "do", "by"}:
        return False
    # In (xs.getD, x) the comma and the sibling are not getter operands.
    return not any(t.value == "," for t in term) or len(separate(ungroup(term))) == 1


def _resolve(scope: PropNames, env: Exports, term: list[Token], shape: Shape) -> Applied | None:
    if not _standalone(term):
        return None
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    expected = _operator_type(scope, env, term, outer) if shape is UNKNOWN else shape
    if binary := _binary(scope, term, outer, expected):
        return binary
    dot = None
    for i in outer:
        if term[i].value in {"fun", "λ", "by", "<|", "$"}:
            break
        if term[i].value == "." and (
            i == 0 or term[i - 1].value == "|>" or term[i - 1].end == term[i].start
        ):
            dot = i
    if dot is not None:
        return _dot(scope, env, term, dot, shape)
    return _prefix(scope, env, term)


def _callback_body(
    scope: PropNames, env: Exports, name: str, term: list[Token], wrapper: str
) -> tuple[bool, Shape | None]:
    local = env | {name: Declaration(False)}
    values = unwrapped(scope, local, ungroup(term), wrapper) if wrapper else []
    if len(values) > 1 and all(named(ungroup(v), name) for v in values):
        return True, None
    body = values[0] if len(values) == 1 else term
    value, written = binding_source(scope, env, name, body, local_inputs)
    if not named(value, name):
        return False, None
    return not wrapper or len(values) == 1, written


def _mapper(
    scope: PropNames, env: Exports, term: list[Token], wrapper: str
) -> tuple[bool, Shape | None]:
    """A written input type fixes the source. A plain identity also links it to the result."""
    term = ungroup(term)
    if len(term) == 1 and term[0].kind == "ident":
        key = canonical(term[0].value)
        if wrapper and standard(scope, env, key, wrapper):
            return True, None
        return not wrapper and scope.operation(key, env) == "id", unary_input(scope, env, key)
    if not (parts := callback_parts(term)) or len(params := lambda_binders(parts[0])) != 1:
        return False, identity_input(scope, env, term)
    name, typ = params[0]
    if typ and not placeholder(typ):
        return False, input_shape(scope, typ, env)
    return _callback_body(scope, env, name, parts[1], wrapper)


def _map_inputs(owner: str, items: list[Operand]) -> Iterator[tuple[int, int, str, list[Token]]]:
    """Each callback corresponds to one receiver parameter. Prod.map has two."""
    fields = ()
    callbacks = []
    for item in items:
        t = item.typ
        if not isinstance(t, Pattern) or item.implicit:
            continue
        if t.owner == "fun":
            result = t.args[0]
            wrapper = ""
            if isinstance(result, Pattern) and len(result.args) == 1:
                wrapper, result = result.owner, result.args[0]
            if isinstance(result, int):
                callbacks.append((result, wrapper, item.term))
        elif t.owner == owner:
            fields = t.args
    if len(callbacks) == len(fields):
        for field, (target, wrapper, body) in zip(fields, callbacks, strict=True):
            if isinstance(field, int):
                yield field, target, wrapper, body


def _mapped(
    scope: PropNames, env: Exports, name: str, items: list[Operand], known: dict[int, FieldType]
) -> None:
    """The output of a standard map with an identity mapper has the input type."""
    if not name.endswith((".map", ".filterMap", ".flatMap", ".bind")):
        return
    for direct, target, wrapper, body in _map_inputs(name.rpartition(".")[0], items):
        identity, written = _mapper(scope, env, body, wrapper)
        if written:
            known.setdefault(direct, written)
        elif identity and direct in known:
            known.setdefault(target, known[direct])
        elif identity and target in known:
            known[direct] = known[target]


def _has_fallback(sig: Signature) -> bool:
    """The fallback and result must share a type parameter in the Init signature."""
    return isinstance(sig.result, int) and any(
        not slot.implicit and slot.typ == sig.result for slot in sig.slots
    )


@dataclass(slots=True)
class LayoutReader:
    """Infer only from typed operands or a written result, never from the proposed field order."""

    scope: PropNames
    env: Exports
    budget: int = 96

    def result(self, term: list[Token]) -> Shape | None:
        """A complete unannotated expression can still return a declared record."""
        value = subject(self.scope, self.env, term)
        if value.inputs or value.witness or value.predicate:
            return None
        ref = self._declared(value)
        return ref if isinstance(ref, Shape) else self.scope.shape(ref) if ref else None

    def _declared(self, value: Declaration, depth: int = 0) -> FieldType:
        if value.value_shape:
            return value.value_shape
        if value.components and depth < 12 and (layout := self._components(value, depth)):
            return layout
        if not value.receiver_type or value.witness or value.data_family:
            return ""
        typ = self.scope._head(value.receiver_type, None)
        if not typ.shape:
            return ""
        if typ.shape.sequence:
            return typ.shape
        return value.receiver_type if typ.shape.fields else ""

    def _components(self, value: Declaration, depth: int) -> Shape | None:
        family = value.receiver_type.removeprefix("_root_.")
        if family in {"Prod", "PProd"} and len(value.components) == 2 and self.budget > 0:
            # A fallback such as (emptyClaim, 42) types the corresponding
            # record in some (x, 42), even before a later field selection.
            self.budget -= 1
            left, right = (self._declared(item, depth + 1) for item in value.components)
            return pair_layout(value, left, right)
        if (
            family in {"List", "Array", "Vector", "Option"}
            and len(value.components) == 1
            and (field := self._declared(value.components[0], depth + 1))
        ):
            return Shape((), constructor=None, sequence=(family, field))
        return None

    def _read(self, tokens: list[Token], depth: int) -> FieldType:
        if self.budget <= 0 or depth >= 12:
            return ""
        self.budget -= 1
        term, typ = annotated(tokens)
        if typ and not placeholder(typ):
            return input_shape(self.scope, typ, self.env) or ""
        if not term or term[0].value in {"⟨", "{", "by", "fun", "λ"}:
            return ""
        if len(term) == 1 and term[0].kind == "ident":
            layout = self._name(canonical(term[0].value))
            if layout or "." not in term[0].value:
                return layout
        return self._expression(term, depth)

    def _name(self, name: str) -> FieldType:
        item = self.scope._head(name, self.env)
        return self._declared(item) if not item.arity or item.arity.accepts(0) else ""

    def _expression(self, term: list[Token], depth: int) -> FieldType:
        if applied := _resolve(self.scope, self.env, term, UNKNOWN):
            sig = layouts().get(applied.call.name)
            if sig and (parts := operands(sig, *applied)):
                known = self._solve(applied, sig, parts, UNKNOWN, depth + 1)
                if result := substitute(sig.result, known):
                    return result
        return self._declared(subject(self.scope, self.env, term))

    def _solve(
        self, entry: Applied, sig: Signature, parts: list[Operand], expected: Shape, depth: int
    ) -> dict[int, FieldType]:
        known: dict[int, FieldType] = {}
        for part in parts:
            if part.implicit and (
                explicit := input_shape(self.scope, ungroup(part.term), self.env)
            ):
                known[part.position] = explicit
            elif part.term is entry.receiver and expected is not UNKNOWN:
                # Dot notation fixes the receiver before a result coercion.
                # A prefix call can instead inherit the written result.
                bind(part.typ, self._read(part.term, depth), known)
        if expected is not UNKNOWN:
            bind(sig.result, expected, known)
        for part in parts:
            if part.implicit or part.typ is None or substitute(part.typ, known):
                continue
            bind(part.typ, self._read(part.term, depth), known)
        _mapped(self.scope, self.env, entry.call.name, parts, known)
        return known

    def _layouts(
        self, term: list[Token], entry: Applied, args: list[Operand], shape: Shape, depth: int
    ) -> Iterator[tuple[list[Token], FieldType]]:
        sig = layouts()[entry.call.name]
        known = self._solve(entry, sig, args, shape, 0)
        for part in args:
            if not part.implicit and (layout := substitute(part.typ, known)):
                if (
                    part.term is entry.receiver
                    and len(part.term) > 1
                    and isinstance(layout, Shape)
                    and all(token is not part.term[-1] for token in term)
                ):
                    # A chained method can occupy one identifier token. Its
                    # shortened prefix is never a span in the original source.
                    yield from self.expected(part.term, layout, depth + 1)
                else:
                    yield part.term, layout

    def resumed(
        self, getter: list[Token], supplied: list[list[Token]], shape: Shape | None
    ) -> Iterator[tuple[list[Token], FieldType]]:
        """A saved getter may receive its fallback before or after the index."""
        if len(getter) < 2 or not (
            entry := _resolve(self.scope, self.env, ungroup(getter), UNKNOWN)
        ):
            return
        if not (sig := layouts().get(entry.call.name)) or not _has_fallback(sig):
            return
        pending = match_layout(sig, *entry)
        if not pending or not pending.missing or pending.rest:
            return
        call = entry.call._replace(args=entry.call.args + supplied)
        full = entry._replace(call=call)
        if args := operands(sig, *full):
            yield from self._layouts(getter, full, args, shape or UNKNOWN, 0)

    def expected(
        self, term: list[Token], shape: Shape = UNKNOWN, depth: int = 0
    ) -> Iterator[tuple[list[Token], FieldType]]:
        """Unify only type parameters linked by the pinned Init signature."""
        if depth >= 12:
            return
        entry = _resolve(self.scope, self.env, term, shape)
        if entry and (sig := layouts().get(entry.call.name)) and (args := operands(sig, *entry)):
            yield from self._layouts(term, entry, args, shape, depth)
        elif stage := staged_call(self.scope, term):
            yield from self.resumed(*stage, shape)
            yield from staged_inputs(self.scope, self.env, stage)
        elif entry and (sig := layouts().get(entry.call.name)) and _has_fallback(sig):
            # A named fallback is already bound when the index is still missing.
            # Only the supplied inputs constrain it, never a later result coercion.
            pending = match_layout(sig, *entry)
            if pending and pending.missing and not pending.rest:
                yield from self._layouts(term, entry, pending.values, UNKNOWN, depth)


def local_inputs(
    scope: PropNames, env: Exports, term: list[Token], expected: Shape | None = None
) -> Iterator[Input]:
    """Resolve a local argument before following its binder to an outer initializer."""
    if expected and expected.sequence and literal_receiver(scope, term):
        owner, field = expected.sequence
        element = field if isinstance(field, Shape) else scope.shape(field)
        if element:
            for value in unwrapped(scope, env, term, owner):
                yield value, element
        return
    for arg, ref in LayoutReader(scope, env).expected(term, expected or UNKNOWN):
        shape = ref if isinstance(ref, Shape) else scope.shape(ref)
        if shape:
            yield arg, shape

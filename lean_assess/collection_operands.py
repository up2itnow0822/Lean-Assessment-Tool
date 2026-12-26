"""Associate a known collection result with its actual operands and callback bodies."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from functools import cache
from typing import NamedTuple

from .application_terms import (
    Call,
    application,
    application_groups,
    atomic_arguments,
    placeholder,
    spine,
)
from .case_values import subject
from .constructor_types import input_shape
from .identifiers import canonical, first_component
from .input_roles import lambda_binders
from .mapped_wrappers import available
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .operand_types import Operand, Pattern, Signature, bind, layouts, operands, substitute
from .prop_types import PropNames
from .record_bindings import binding_source, named, unary_input
from .signature_terms import annotated
from .specialization import callback_parts
from .type_arguments import matched_operands
from .type_terms import group_indices, matching_pairs, ungroup
from .value_scope import complete_application, literal_receiver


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


def _resolve(scope: PropNames, env: Exports, term: list[Token], shape: Shape) -> Applied | None:
    if not term or term[0].value in {"let", "have", "fun", "λ", "if", "match", "do", "by"}:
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


def _mapper(scope: PropNames, env: Exports, term: list[Token]) -> tuple[bool, Shape | None]:
    """A written input type fixes the source. A plain identity also links it to the result."""
    term = ungroup(term)
    if len(term) == 1 and term[0].kind == "ident":
        key = canonical(term[0].value)
        return scope.operation(key, env) == "id", unary_input(scope, env, key)
    if not (parts := callback_parts(term)) or len(params := lambda_binders(parts[0])) != 1:
        return False, None
    name, typ = params[0]
    if typ and not placeholder(typ):
        return False, input_shape(scope, typ, env)
    value, written = binding_source(scope, env, name, parts[1])
    return (not written, written) if named(value, name) else (False, None)


def _map_inputs(owner: str, items: list[Operand]) -> Iterator[tuple[int, int, list[Token]]]:
    """Each callback corresponds to one receiver parameter. Prod.map has two."""
    fields = ()
    callbacks = []
    for item in items:
        t = item.typ
        if not isinstance(t, Pattern) or item.implicit:
            continue
        if t.owner == "fun" and isinstance(t.args[0], int):
            callbacks.append((t.args[0], item.term))
        elif t.owner == owner:
            fields = t.args
    if len(callbacks) == len(fields):
        for field, (target, body) in zip(fields, callbacks, strict=True):
            if isinstance(field, int):
                yield field, target, body


def _mapped(
    scope: PropNames, env: Exports, name: str, items: list[Operand], known: dict[int, FieldType]
) -> None:
    """The output of a standard map with an identity mapper has the input type."""
    if not name.endswith(".map"):
        return
    for direct, target, body in _map_inputs(name.rpartition(".")[0], items):
        identity, written = _mapper(scope, env, body)
        if written:
            known.setdefault(direct, written)
        elif identity and direct in known:
            known.setdefault(target, known[direct])
        elif identity and target in known:
            known[direct] = known[target]


def _staged_call(
    scope: PropNames, term: list[Token]
) -> tuple[list[Token], list[list[Token]]] | None:
    """Keep a grouped callee intact, including its projections and any supplied index."""
    term = ungroup(term)
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    if len(outer) < 2 or term[0].value in {"let", "fun", "λ", "by", "if", "match", "do"}:
        return None
    if any(
        scope.operator_override(term[i].value) for i in outer if term[i].value in {"|>", "<|", "$"}
    ):
        return None
    parts = application_groups(term, outer)
    if len(parts) < 2:
        return None
    head = parts[0]
    if head[0] is term[0]:
        return (head, parts[1:]) if atomic_arguments(parts[1:]) else None
    # A forward pipe supplies its left operand to the entire right-hand
    # side. In particular a dot after an index belongs to the callee.
    pipe = term.index(head[0]) - 1
    if head[0].value == "." or any(term[i].value in {"<|", "$"} for i in outer):
        return None
    return term[pipe + 1 :], [term[:pipe]]


def _staged_inputs(
    scope: PropNames, env: Exports, term: list[Token]
) -> Iterator[tuple[list[Token], FieldType]]:
    """Read the remaining signature in the callee's lexical scope."""
    if not (stage := _staged_call(scope, term)):
        return
    head, args = stage
    if head[0].kind != "ident" and head[0].value != "(":
        return
    fn = subject(scope, env, head)
    if fn.witness or fn.predicate or not complete_application(fn.inputs, args, False):
        return
    for param, arg in matched_operands(fn.inputs, args, False):
        if param.shape and param.proof is False and not param.implicit:
            yield arg, param.shape


@dataclass(slots=True)
class LayoutReader:
    """Infer only from typed operands or a written result, never from the proposed field order."""

    scope: PropNames
    env: Exports
    budget: int = 96

    def _declared(self, value: Declaration, depth: int = 0) -> FieldType:
        if value.value_shape:
            return value.value_shape
        family = value.receiver_type.removeprefix("_root_.")
        if (
            depth < 12
            and family in {"List", "Array", "Vector", "Option"}
            and len(value.components) == 1
            and (field := self._declared(value.components[0], depth + 1))
        ):
            return Shape((), constructor=None, sequence=(family, field))
        if not value.receiver_type or value.witness or value.data_family:
            return ""
        typ = self.scope._head(value.receiver_type, None)
        if not typ.shape:
            return ""
        if typ.shape.sequence:
            return typ.shape
        return value.receiver_type if typ.shape.fields else ""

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

    def expected(
        self, term: list[Token], shape: Shape = UNKNOWN
    ) -> Iterator[tuple[list[Token], FieldType]]:
        """Unify only type parameters linked by the pinned Init signature."""
        entry = _resolve(self.scope, self.env, term, shape)
        if (
            not entry
            or not (sig := layouts().get(entry.call.name))
            or not (args := operands(sig, *entry))
        ):
            yield from _staged_inputs(self.scope, self.env, term)
            return
        known = self._solve(entry, sig, args, shape, 0)
        for part in args:
            if not part.implicit and (layout := substitute(part.typ, known)):
                yield part.term, layout

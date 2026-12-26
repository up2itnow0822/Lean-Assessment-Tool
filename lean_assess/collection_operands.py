"""Associate a known collection result with its actual operands and callback bodies."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from functools import cache
from typing import NamedTuple

from .application_terms import Call, application, placeholder
from .case_values import subject
from .constructor_types import input_shape
from .identifiers import canonical, first_component
from .mapped_wrappers import available
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .operand_types import Operand, Pattern, Signature, bind, layouts, operands, substitute
from .prop_types import PropNames
from .signature_terms import annotated
from .specialization import lambda_parts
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
    name = owner + "." + fn.name
    if name not in layouts() or not available(scope, env, "_root_." + name):
        return None
    return Applied(Call(name, fn.args, False), receiver)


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
    if first and canonical(term[0].value) == fn.name:
        if scope._find(fn.name, None) and first_component(first) not in env:
            return None
        return _method(
            scope, env, Call(field, fn.args, fn.explicit), [replace(term[0], value=first)]
        )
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


def _identity(scope: PropNames, env: Exports, term: list[Token]) -> bool:
    term = ungroup(term)
    if len(term) == 1:
        return scope.operation(canonical(term[0].value), env) == "id"
    if parts := lambda_parts(term):
        params, body = parts
        value = ungroup(body)
        return (
            len(params) == len(value) == 1
            and params[0].value == value[0].value
            and params[0].kind == "ident"
        )
    return False


def _mapped(
    scope: PropNames, env: Exports, name: str, items: list[Operand], known: dict[int, FieldType]
) -> None:
    """The output of a standard map with an identity mapper has the input type."""
    if not name.endswith(".map"):
        return
    direct = None
    target = None
    for item in items:
        t = item.typ
        if not isinstance(t, Pattern) or item.implicit:
            continue
        if t.owner == "fun" and _identity(scope, env, item.term):
            target = t.args[0]
        elif t.owner == name.rpartition(".")[0]:
            direct = t.args[0]
    if isinstance(target, int) and isinstance(direct, int) and direct in known:
        known.setdefault(target, known[direct])


@dataclass(slots=True)
class LayoutReader:
    """Infer only from typed operands or a written result, never from the proposed field order."""

    scope: PropNames
    env: Exports
    budget: int = 96

    def _declared(self, value: Declaration) -> FieldType:
        if value.value_shape:
            return value.value_shape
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
                return substitute(
                    sig.result, self._solve(applied.call.name, sig, parts, UNKNOWN, depth + 1)
                )
        return self._declared(subject(self.scope, self.env, term))

    def _solve(
        self, name: str, sig: Signature, parts: list[Operand], expected: Shape, depth: int
    ) -> dict[int, FieldType]:
        known: dict[int, FieldType] = {}
        for part in parts:
            if part.implicit and (
                explicit := input_shape(self.scope, ungroup(part.term), self.env)
            ):
                known[part.position] = explicit
        if expected is not UNKNOWN:
            bind(sig.result, expected, known)
        for part in parts:
            if part.implicit or part.typ is None or substitute(part.typ, known):
                continue
            bind(part.typ, self._read(part.term, depth), known)
        _mapped(self.scope, self.env, name, parts, known)
        return known

    def expected(
        self, term: list[Token], shape: Shape = UNKNOWN
    ) -> Iterator[tuple[list[Token], FieldType]]:
        """Unify only type parameters linked by the pinned Init signature."""
        if not (entry := _resolve(self.scope, self.env, term, shape)):
            return
        sig = layouts().get(entry.call.name)
        if not sig or not (args := operands(sig, *entry)):
            return
        known = self._solve(entry.call.name, sig, args, shape, 0)
        for part in args:
            if not part.implicit and (layout := substitute(part.typ, known)):
                yield part.term, layout

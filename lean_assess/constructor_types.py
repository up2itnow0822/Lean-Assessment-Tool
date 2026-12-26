"""Carry constructor positions through a bounded written data type."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Protocol

from .identifiers import canonical
from .model import Token
from .names import Declaration, Exports, FieldType, Shape, Variable
from .precedence import spells
from .syntax import QUANTIFIERS
from .type_terms import (
    ARROWS,
    LOW_PRECEDENCE,
    OUTER_TYPE_OPERATORS,
    Binding,
    atoms,
    element_type,
    group_indices,
    lambda_arrow,
    matching_pairs,
    subtype_carrier,
    typed_binders,
    ungroup,
)


class InputScope(Protocol):
    def _head(
        self, name: str, binders: Exports | None, supplied: int | None = None
    ) -> Declaration: ...

    def section_variable(self, name: str) -> Variable | None: ...

    def nominal(self, name: str) -> str: ...

    def standard_optional(self, name: str) -> bool: ...

    def operator_override(self, marker: str) -> bool: ...

    def role(self, domain: list[Token], local: Exports) -> bool | None: ...

    def binding(self, typ: list[Token], binders: Exports) -> Declaration: ...

    def binding_result(
        self, parts: Binding, binders: Exports | None, depth: int
    ) -> tuple[list[Token], Exports | None]: ...


def written_carrier(term: list[Token]) -> list[Token] | None:
    """A subtype predicate can explicitly bind its carrier, including a proposition."""
    if not term or term[0].value.removeprefix("_root_.") != "Subtype":
        return subtype_carrier(term)
    body = ungroup(term[1:])
    if not body or body[0].value not in {"fun", "λ"}:
        return None
    if not (arrow := lambda_arrow(body[1:])):
        return None
    bindings = list(typed_binders(body[1 : arrow + 1], bare=True))
    return bindings[0][1] if len(bindings) == 1 else None


def infix_product(scope: InputScope, typ: list[Token], marker: str = "×") -> list[list[Token]]:
    """Both × and ×' associate to the right. Only the latter can contain proofs."""
    if not any(t.value == "×" for t in typ):
        return []
    outer = group_indices(typ, matching_pairs(typ), 0, len(typ))
    if any(
        typ[i].value in ARROWS | LOW_PRECEDENCE | OUTER_TYPE_OPERATORS | QUANTIFIERS for i in outer
    ):
        return []
    split = next((i for i in outer if typ[i].value == "×"), 0)
    primed = spells(typ, split, ("×", "'"))
    right = split + 1 + int(primed)
    if not split or right >= len(typ) or primed != (marker == "×'") or typ[right].value == "'":
        return []
    if scope.operator_override(marker):
        return []
    return [typ[:split], typ[right:]]


def product_fields(
    scope: InputScope, local: Exports, term: list[Token]
) -> tuple[list[Token], list[Token], bool | None, bool | None] | None:
    """Use the domains of Lean's PProd in order, even when only one is a proof."""
    terms = infix_product(scope, term, "×'")
    if not terms:
        head = canonical(term[0].value)
        if not scope._head(head, local, 2).polymorphic_product:
            return None
        terms = atoms(term[1:])
    if len(terms) != 2:
        return None
    a, b = terms
    return a, b, scope.role(a, local), scope.role(b, local)


def data_product(scope: InputScope, typ: list[Token], local: Exports) -> bool:
    """A mixed PProd is data even as a field of a larger product."""
    if len(typ) < 3:
        return False
    if infix_product(scope, typ):
        return True
    if typ[0].value.removeprefix("_root_.") != "PProd" and not any(t.value == "'" for t in typ):
        return False
    pair = product_fields(scope, local, typ)
    return bool(pair and (pair[2] is False or pair[3] is False))


@dataclass(slots=True)
class Layout:
    scope: InputScope
    local: Exports

    def read(self, typ: list[Token], depth: int) -> FieldType:
        if depth > 16 or not 1 <= len(typ) <= 96:
            return ""
        term = ungroup(typ)
        if not term:
            return ""
        head = canonical(term[0].value)
        if len(term) == 1:
            return self._record(head, term, depth)
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        if split := self._infix(term, outer, depth):
            return split
        return self._application(head, term, outer, depth)

    def _application(self, head: str, term: list[Token], outer: list[int], depth: int) -> FieldType:
        owner = head.removeprefix("_root_.")
        if owner in {"Prod", "PProd"}:
            return self._named_product(head, term, depth)
        if (carrier := written_carrier(term)) is not None and (
            head == "{" or self._standard(head, "Subtype")
        ):
            return self._subtype(carrier, depth)
        if (
            owner in {"List", "Array", "Option", "Vector"}
            and self._standard(head, owner)
            and (item := self.read(element_type(term, "_root_." + owner), depth + 1))
        ):
            base = self.scope._head(head, self.local).shape or Shape((), constructor=None)
            return replace(base, sequence=(owner, item))
        if any(term[i].kind == "symbol" and term[i].value not in {"(", "{"} for i in outer[1:]):
            return ""
        return self._record(head, term, depth)

    def _infix(self, term: list[Token], outer: list[int], depth: int) -> Shape | None:
        if any(term[i].value in LOW_PRECEDENCE | {"⊕", "⟶"} for i in outer):
            return None
        arrow = next((i for i in outer if term[i].value in ARROWS), None)
        if arrow is not None:
            # A dependent binder can shadow a structure name in the result.
            if any(t.value == ":" for t in term[:arrow]):
                return None
            body = self.read(term[arrow + 1 :], depth + 1)
            return Shape((), constructor=None, callback=body) if body else None
        if fields := infix_product(self.scope, term):
            return self._product(fields[0], fields[1], depth)
        if any(term[i].value == "×" for i in outer):
            return self._polymorphic(term, depth)
        return None

    def _polymorphic(self, term: list[Token], depth: int) -> Shape | None:
        if not (pair := product_fields(self.scope, self.local, term)):
            return None
        a, b, x, y = pair
        return Shape(
            (("fst", x), ("snd", y)),
            ("α", "β"),
            field_types=(self.read(a, depth + 1), self.read(b, depth + 1)),
            polymorphic_product=True,
        )

    def _named_product(self, head: str, term: list[Token], depth: int) -> FieldType:
        if head.removeprefix("_root_.") == "PProd" and (shape := self._polymorphic(term, depth)):
            return shape
        if not self._standard(head, "Prod"):
            return self._record(head, term, depth)
        parts = atoms(term[1:])
        if len(parts) != 2:
            return ""
        return self._product(parts[0], parts[1], depth) or ""

    def _product(self, first: list[Token], second: list[Token], depth: int) -> Shape | None:
        left = self.read(first, depth + 1)
        right = self.read(second, depth + 1)
        return Shape.pair(left, right) if left or right else None

    def _standard(self, head: str, owner: str) -> bool:
        return self.scope._head(head, self.local) is self.scope._head("_root_." + owner, None)

    def _record(self, head: str, term: list[Token], depth: int) -> FieldType:
        if term[0].kind != "ident":
            return ""
        shape = self.scope._head(head, self.local).shape
        if not shape:
            return ""
        if not depth:
            return shape
        name = self.scope.nominal(head)
        return name if name.startswith("_root_.") else ""

    def _subtype(self, carrier: list[Token], depth: int) -> FieldType:
        shape = self.scope._head("_root_.Subtype", None).shape
        if not shape:
            return ""
        if carrier and self.scope.role(carrier, self.local) is True:
            return replace(shape, fields=(("val", True), ("property", True)))
        first = self.read(carrier, depth + 1)
        return replace(shape, field_types=(first, "")) if first else shape


def input_shape(scope: InputScope, typ: list[Token], local: Exports) -> Shape | None:
    """Only a top-level record needs its complete layout immediately."""
    value = Layout(scope, local).read(typ, 0)
    return value if isinstance(value, Shape) else None


def field_type(scope: InputScope, typ: list[Token], local: Exports) -> FieldType:
    """Retain the names of nested records in their defining scope."""
    return Layout(scope, local).read(typ, 1)


def parameter_type(
    scope: InputScope, typ: list[Token], local: Exports
) -> tuple[bool | None, Shape | None]:
    """A function returning a known record and an ordinary product are data."""
    role = scope.role(typ, local)
    if role is True:
        return True, None
    shape = input_shape(scope, typ, local)
    if shape and shape.polymorphic_product and any(proof is False for _, proof in shape.fields):
        # The sort of PProd is the maximum. One data component suffices.
        return False, shape
    if role is False or (shape and (shape.product or shape.callback)):
        return False, shape
    return None, None


def type_abbreviation(
    scope: InputScope, decl: Declaration, typ: list[Token], rhs: list[Token], local: Exports
) -> Declaration:
    """Keep the layout in the declaring namespace, even through a second name."""
    if typ and typ[0].value not in {"Type", "Sort"}:
        return decl
    shape = input_shape(scope, rhs, local)
    if shape and not shape.callback:
        return replace(decl, shape=shape, data_family=True)
    return decl

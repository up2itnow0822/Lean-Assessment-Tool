"""Share evidence about a value only at matching positions in a homogeneous equality.

In PProd.mk h price = PProd.mk p amount the first values have the same
type and so do the second. Nothing says that h and amount have the same
type. An opaque helper into a container need not preserve its input type.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .application_terms import atoms
from .identifiers import canonical, first_component
from .model import Span, Token
from .names import Exports, TypeArguments
from .prop_types import DATA_TYPES, PropNames
from .signature_terms import Call, Equation, annotated, application
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import ungroup

# Only the core constructors below carry their type arguments injectively.
# A reducible user function can wrap or discard its parameter entirely.
_FAMILY = {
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
_FAMILIES = set(_FAMILY.values())
Path = tuple[tuple[str, str], ...]


@dataclass
class _Shared:
    scope: PropNames
    local: Exports
    values: dict[Span, Path] = field(default_factory=dict)
    facts: dict[Path, set[bool]] = field(default_factory=dict)

    def _add(self, path: Path, proof: bool | None) -> None:
        if proof is not None:
            self.facts.setdefault(path, set()).add(proof)

    def _type(self, typ: list[Token], path: Path) -> None:
        self._add(path, self.scope.role(typ, self.local))
        fields = atoms(ungroup(typ))
        if not fields or len(fields) > 3:
            return
        head = canonical(fields[0][0].value)
        owner = head.removeprefix("_root_.")
        if owner in _FAMILIES and head not in self.local and not self.scope._visible(head):
            for var, arg in zip(("α", "β"), fields[1:], strict=False):
                self._type(arg, (*path, (owner, var)))

    def _leaf(self, token: Token, path: Path) -> None:
        if token.kind in {"literal", "number"}:
            self._add(path, False)
        elif item := self.local.get(canonical(token.value)):
            if item.witness:
                self._add(path, True)
            elif item.receiver_type.removeprefix("_root_.") in DATA_TYPES:
                self._add(path, False)

    def _fields(self, call: Call, sig: TypeArguments, path: Path, depth: int) -> None:
        name = call.name
        family = _FAMILY.get(name.removeprefix("_root_."))
        if not family or self.scope._visible(name):
            return
        matched = list(matched_operands(sig.slots, call.args, call.explicit))
        if len(matched) != len(call.args):
            return
        if sum(not s.implicit for s, _ in matched) != sum(not s.implicit for s in sig.slots):
            return
        for slot, value in matched:
            if slot.implicit:
                self._type(value, (*path, (family, slot.name)))
            elif slot.variable and not slot.nested:
                self.visit(value, (*path, (family, slot.variable)), depth + 1)

    def visit(self, tokens: list[Token], path: Path = (), depth: int = 0) -> None:
        if not tokens or depth >= 24:
            return
        self.values[tokens[0].start, tokens[-1].end] = path
        term, typ = annotated(tokens)
        if typ:
            self._type(typ, path)
        if len(term) == 1:
            self._leaf(term[0], path)
            return
        call = application(term)
        if not call or first_component(call.name) in self.local:
            return
        sig = signature_of(call.name, self.scope._head(call.name, self.local))
        if not sig:
            return
        if sig.direct_result:
            for item in result_operands(sig, call.args, call.explicit):
                self.visit(item, path, depth + 1)
        else:
            self._fields(call, sig, path, depth)


def shared_roles(eq: Equation, scope: PropNames, local: Exports) -> dict[Span, bool]:
    """Use one unambiguous constraint per path. HEq does not share any positions."""
    if not eq.homogeneous or not any(
        t.value in {"by", "sorry", "admit", "_"} for term in eq.terms for t in term
    ):
        return {}
    shared = _Shared(scope, local)
    if eq.domain:
        shared._type(eq.domain, ())
    for term in eq.terms:
        shared.visit(term)
    facts = {path: next(iter(values)) for path, values in shared.facts.items() if len(values) == 1}
    return {key: facts[path] for key, path in shared.values.items() if path in facts}

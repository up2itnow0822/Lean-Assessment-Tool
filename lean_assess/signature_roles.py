"""Share evidence about a value only at matching positions in a homogeneous equality.

In PProd.mk h price = PProd.mk p amount the first values have the same
type and so do the second. Nothing says that h and amount have the same
type. An opaque helper into a container need not preserve its input type.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .application_terms import applied_lambda, atoms, data_result
from .identifiers import canonical, first_component
from .local_terms import proof_value
from .model import Span, Token
from .names import Exports, TypeArguments
from .prop_types import DATA_TYPES, PropNames
from .signature_terms import Call, Equation, annotated, application, branches, pieces
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import Binding, local_binding, match_results, ungroup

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

    owners: dict[Path, set[str]] = field(default_factory=dict)
    pending: list[tuple[_Shared, list[Token], Path, int]] = field(default_factory=list)
    aliases: dict[str, tuple[_Shared, list[Token]]] = field(default_factory=dict)

    def _owner(self, path: Path, owner: str) -> None:
        self.owners.setdefault(path, set()).add(owner)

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
            self._owner(path, owner)
            for var, arg in zip(("α", "β"), fields[1:], strict=False):
                self._type(arg, (*path, (owner, var)))

    def _known(self, term: list[Token]) -> bool | None:
        """Look up an operand in its original scope before considering core names."""
        if self.scope.proof_alias(term, self.local) or proof_value(term, self.scope, self.local):
            return True
        if data_result(term):
            return False
        if term[0].kind != "ident":
            return None
        name = canonical(term[0].value)
        decl = self.scope._head(name, self.local)
        if decl.witness:
            return None
        if decl.data_result or decl.receiver_type.removeprefix("_root_.") in DATA_TYPES:
            return False
        return None

    def _binding(self, binding: Binding, path: Path, depth: int) -> None:
        name, header, typ, value, body = binding
        env = self.scope.helper_binders(header, self.local)
        decl = self.scope.typed_value(typ, env, header) if typ else self.scope.inferred(value, env)
        aliases = self.aliases.copy()
        if name:
            env = self.local | {name: decl}
            if header:
                aliases.pop(name, None)
            else:
                aliases[name] = (self, value)
        replace(self, local=env, aliases=aliases).visit(body, path, depth + 1)

    def _lambda(self, term: list[Token], path: Path, depth: int) -> bool:
        result = applied_lambda(term, self.scope.notation.argument)
        if not result:
            return False
        params, body = result
        aliases = self.aliases.copy()
        env = self.local.copy()
        for name, typ, value in params:
            aliases[name] = (self, value)
            env[name] = (
                self.scope.typed_value(typ, env) if typ else self.scope.inferred(value, self.local)
            )
        replace(self, local=env, aliases=aliases).visit(body, path, depth + 1)
        return True

    def _anonymous(self, term: list[Token], path: Path, depth: int) -> None:
        """Wait for the opposite operand before assigning ⟨...⟩ fields to a type."""
        owners = self.owners.get(path)
        if not owners or len(owners) != 1:
            return
        family = next(iter(owners))
        arity = {"Prod": 2, "PProd": 2, "PLift": 1, "ULift": 1}.get(family)
        fields = list(pieces(term))
        if len(fields) != arity:
            return
        for var, (arg, _) in zip(("α", "β"), fields, strict=False):
            self.visit(arg, (*path, (family, var)), depth + 1)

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
        self._owner(path, family)
        for slot, value in matched:
            if slot.implicit:
                self._type(value, (*path, (family, slot.name)))
            elif slot.variable and not slot.nested:
                target = (*path, (family, slot.variable))
                if family in {"Option", "Prod", "List", "ULift", "Sum"}:
                    self._add(target, False)
                self.visit(value, target, depth + 1)

    def visit(self, tokens: list[Token], path: Path = (), depth: int = 0) -> None:
        if not tokens or depth >= 24:
            return
        key = tokens[0].start, tokens[-1].end
        # Each written initializer needs one visit, even after repeated aliases.
        if key in self.values:
            return
        self.values[key] = path
        term, typ = annotated(tokens)
        if typ:
            self._type(typ, path)
        if not term:
            return
        if term[0].value == "⟨":
            self.pending.append((self, term, path, depth))
            return
        if self._nested(term, path, depth):
            return
        if (role := self._known(term)) is not None:
            self._add(path, role)
            return
        if len(term) > 1:
            self._application(term, path, depth)

    def _nested(self, term: list[Token], path: Path, depth: int) -> bool:
        if len(term) == 1 and (source := self.aliases.get(canonical(term[0].value))):
            origin, value = source
            origin.visit(value, path, depth + 1)
            return True
        if local := local_binding(term):
            self._binding(local, path, depth)
            return True
        if arms := branches(term):
            for value in arms[1:]:
                self.visit(value, path, depth + 1)
            return True
        if term[0].value == "match":
            for value in match_results(term):
                self.visit(value, path, depth + 1)
            return True
        if [t.value for t in term[:2]] == ["by", "exact"]:
            self.visit(term[2:], path, depth + 1)
            return True
        return self._lambda(term, path, depth)

    def _application(self, term: list[Token], path: Path, depth: int) -> None:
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


def _needs_roles(eq: Equation) -> bool:
    return any(
        t.value in {"by", "sorry", "admit", "_", "⟨"} or t.value.removeprefix("_root_.") in _FAMILY
        for term in eq.terms
        for t in term
    )


def shared_roles(eq: Equation, scope: PropNames, local: Exports) -> dict[Span, bool]:
    """Use one unambiguous constraint per path. HEq does not share any positions."""
    if not eq.homogeneous or not _needs_roles(eq):
        return {}
    shared = _Shared(scope, local)
    if eq.domain:
        shared._type(eq.domain, ())
    for term in eq.terms:
        shared.visit(term)
    # Further anonymous fields discovered here follow their parent.
    for owner, operand, place, depth in shared.pending:
        owner._anonymous(operand, place, depth)
    facts = {path: next(iter(values)) for path, values in shared.facts.items() if len(values) == 1}
    return {key: facts[path] for key, path in shared.values.items() if path in facts}

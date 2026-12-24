"""Conservative source recognition of common proof types, without evaluating a project."""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .domain_names import shadows_type
from .identifiers import canonical, first_component
from .model import Token
from .names import Arity, Declaration, Exports, Parameters, Record, Shape
from .notation import SCALAR_TYPES, Judgments, scalar_types
from .parameters import declared_inputs, parameters, register_variables, type_section
from .precedence import Product, relations_in
from .resolution import DATA, Resolution
from .section_vars import SectionSlots
from .specialization import arity, declared_result, lambda_parts, specialized, type_argument
from .syntax import FUN_ARROWS, LOCAL_BINDINGS, TYPES, VALUES, Command, Scope, outer_indices
from .type_terms import (
    applied_lambda,
    codomain,
    group_indices,
    hoare_triple,
    is_predicate_type,
    let_parts,
    matching_pairs,
    projection_name,
    result_forms,
    typed_binders,
    ungroup,
)

PROOF_VALUES = {"rfl", "trivial", "True.intro", "Eq.refl", "And.intro", "Or.inl", "Or.inr"}


def proof_head(tokens: list[Token]) -> int | None:
    start = 0
    while start < len(tokens) and tokens[start].value in {"by", "exact", "(", "show_term"}:
        start += 1
    return start if start < len(tokens) and tokens[start].value in PROOF_VALUES else None


def proof_value(tokens: list[Token]) -> bool:
    """A proof piped into another computation is only its input."""
    start = proof_head(tokens)
    return start is not None and not any(
        tokens[i].value in {"|>", "▸", ","} for i in outer_indices(tokens, start)
    )


def _receiver(decl: Declaration, typ: list[Token], scope: Resolution) -> Declaration:
    """Remember a nominal return type for a later field or method lookup."""
    if typ and not decl.predicate and (result := codomain(typ)):
        # The borrow annotation on a parameter changes its calling convention.
        if result[:2] == ["@", "&"] and len(result) > 2:
            result = result[2:]
        return replace(decl, receiver_type=scope.nominal(canonical(result[0])))
    return decl


def _standard_bool(cmd: Command, name: str, body: int) -> bool:
    """Do not let the definition of Bool itself suppress the built-in coercion."""
    if name != "Bool" or cmd.kind != "inductive":
        return False
    constructors = ["|", "false", ":", "Bool", "|", "true", ":", "Bool"]
    return [t.value for t in cmd.tokens[body:]] == constructors


@dataclass(frozen=True, slots=True)
class Registration:
    """The completed signature to publish once the declaration has been scanned."""

    typ: list[Token]
    body: int
    record: Record
    inputs: Parameters
    witness: bool


@dataclass
class PropNames(Resolution):
    notation: Judgments = field(default_factory=Judgments)
    section_slots: SectionSlots = field(default_factory=SectionSlots)

    def bool_visible(self, binders: Exports | None = None) -> bool:
        if binders and "Bool" in binders:
            return False
        return self._resolve("Bool").builtin_bool

    def _declared(
        self,
        typ: list[Token],
        header: list[Token] | None = None,
        protected: bool = False,
        binders: Exports | None = None,
    ) -> Declaration:
        visible = not any(t.value == "Bool" for t in typ) or self.bool_visible(binders)
        decl = declared_result(typ, header, protected, builtin_bool=visible)
        if decl.predicate or decl.parameter or len(typ) != 1 or typ[0].kind != "ident":
            return decl
        name = canonical(typ[0].value)
        domain = self._head(name, binders).predicate_domain
        if domain is None or (header and shadows_type(header, name)):
            return decl
        return replace(decl, predicate=True, arity=domain)

    def binding(
        self, typ: list[Token], binders: Exports, header: list[Token] | None = None
    ) -> Declaration:
        """Remember a simple nominal type for later dot notation."""
        return _receiver(self._declared(typ, header, binders=binders), typ, self)

    def binders(self, tokens: list[Token], outer: Exports | None = None) -> Exports:
        result = dict(outer or {})
        previous = None
        predicate = Declaration(False)
        for name, typ in typed_binders(tokens):
            if typ is not previous:
                predicate = self.binding(typ, result)
                previous = typ
            result[canonical(name)] = predicate
        return result

    def shape(self, name: str) -> Shape | None:
        return self._resolve(canonical(name)).shape

    def infer_proposition(self, domain: list[Token], local: Exports) -> None:
        """In [Decidable p], Lean can infer that the untyped p is a proposition."""
        if len(domain) != 2 or domain[1].kind != "ident":
            return
        head, arg = (canonical(t.value) for t in domain)
        if head not in {"Decidable", "_root_.Decidable"} or head in local or "." in arg:
            return
        if not self._resolve(head).proposition_input:
            return
        # Do not reclassify a known value or an existing type that may
        # have its own coercion to Prop.
        decl = local.get(arg) if arg in local else self._find(arg, None)
        if decl is None or decl == Declaration(False):
            local[arg] = Declaration(True)

    def role(self, domain: list[Token], local: Exports) -> bool | None:
        """True for evidence, False for known data, None for an unresolved type."""
        if self.proposition(domain, local):
            return True
        result = codomain(scalar_types(domain, self._scope_active))
        return False if result and (result[0] in DATA or result[0] in SCALAR_TYPES) else None

    def _function_binders(self, head: list[Token], outer: Exports | None = None) -> Exports:
        """A bare binder in a lambda or inferred definition also shadows outer names."""
        local = self.binders(head, outer)
        bare = []
        binding = Declaration(False)
        for i in outer_indices(head):
            if head[i].value == ":":
                binding = self.binding(head[i + 1 :], local)
                break
            if head[i].value in {":=", "where", "|"}:
                break
            if head[i].kind == "ident":
                bare.append(canonical(head[i].value))
        local.update(dict.fromkeys(bare, binding))
        return local

    def update(self, cmd: Command, scope: Scope) -> None:
        self.namespace = scope.namespace
        self.exporting = scope.exported_signature(cmd)
        depth = len(scope.stack)
        self.section_slots.advance(self.variables, cmd, depth)
        self.opened.update(cmd, depth, self.open_targets)
        self.notation.update(cmd, scope, self.opened, self._resolve)
        if cmd.kind == "export":
            self.export(cmd)
        if cmd.kind == "variable":
            register_variables(self, cmd.rest, depth)
        if cmd.kind == "end":
            for bindings in self.variables.values():
                while bindings and bindings[-1].depth > depth:
                    bindings.pop()
            self.variables = {k: v for k, v in self.variables.items() if v}

    def inputs(
        self,
        cmd: Command,
        scope: Scope,
        typ: list[Token],
        body: int,
        visible: list[Token],
        captured: set[str],
    ) -> Parameters:
        if cmd.kind not in {"def", "abbrev", "opaque", "axiom", "constant"}:
            return ()
        header = cmd.header(typ, body)
        return parameters(
            self, canonical(scope.name(cmd)), header[cmd.head + 2 :], typ, visible, captured
        )

    def _signature(self, cmd: Command, sig: Registration) -> Declaration:
        header = cmd.header(sig.typ, sig.body)
        decl = self._result_type(cmd, sig, header)
        slots = sig.inputs
        if cmd.kind in TYPES and decl.predicate:
            slots = type_section(self, cmd, header[cmd.head + 2 :], sig.typ, sig.record)
        return declared_inputs(decl, cmd, header, sig.typ, slots)

    def _result_type(self, cmd: Command, sig: Registration, header: list[Token]) -> Declaration:
        typ, body = sig.typ, sig.body
        protected = "protected" in cmd.modifiers
        decl = (
            Declaration(True, protected)
            if sig.record.inferred
            else self._declared(typ, header, protected)
        )
        if cmd.kind in VALUES and not typ and body < len(cmd.tokens):
            local = self._function_binders(header[cmd.head + 2 :])
            rhs = cmd.tokens[body:]
            decl = self.inferred(rhs, local, protected)
            if len(header) == cmd.head + 3 and header[-1].value == ":=":
                decl = self._alias_signature(rhs, decl)
        elif (
            cmd.kind == "abbrev"
            and len(header) == cmd.head + 2
            and typ
            and typ[0].value in {"Type", "Sort"}
        ):
            decl = self._alias_signature(cmd.tokens[body:], decl)
        return decl

    def register(self, cmd: Command, scope: Scope, sig: Registration) -> None:
        typ, body, record = sig.typ, sig.body, sig.record
        decl = self._signature(cmd, sig)
        name = canonical(scope.name(cmd))
        if sig.inputs:
            decl = replace(decl, inputs=sig.inputs)
        if cmd.kind in VALUES and ("." in name or decl.arity == Arity(0, 0)):
            decl = _receiver(decl, typ, self)
        if _standard_bool(cmd, name, body):
            decl = replace(decl, builtin_bool=True)
        if record.shape:
            decl = replace(decl, shape=record.shape)
        if sig.witness:
            decl = replace(decl, witness=True)
        self.names.register(name, decl, record.projections, scope.exposed(cmd))

    def _alias_signature(self, rhs: list[Token], decl: Declaration) -> Declaration:
        """Keep predicate types separate from aliases for the functions themselves."""
        term = ungroup(rhs)
        if term and term[-1].value in {"Prop", "0"} and is_predicate_type(term):
            return replace(decl, predicate_domain=arity([], term))
        if len(term) == 2 and term[0].value == "@":
            term = term[1:]
        if len(term) == 1 and term[0].kind == "ident":
            name = canonical(term[0].value)
            if domain := self._resolve(name).predicate_domain:
                return replace(decl, predicate_domain=domain)
            if args := self.call(name, {}):
                return replace(decl, inputs=tuple(replace(p, receiver=False) for p in args))
        return decl

    def _unapplied(self, tokens: list[Token], local: Exports | None) -> Arity | None:
        """Aliases and relation arguments may pass the predicate function itself."""
        arg = ungroup(tokens)
        if len(arg) != 1 or arg[0].kind != "ident":
            return None
        name = canonical(arg[0].value)
        # A method reference already supplies the receiver.
        decl = local.get(name) if local and first_component(name) in local else self._resolve(name)
        if decl and decl.predicate and decl.arity and decl.arity.required:
            return decl.arity
        return None

    def inferred(
        self, rhs: list[Token], local: Exports | None, protected: bool = False, depth: int = 0
    ) -> Declaration:
        if not rhs or rhs[0].value in {"by", "do", "|"}:
            return Declaration(False, protected)
        if depth < 16 and (parts := lambda_parts(rhs)):
            head, body = parts
            result = self.inferred(body, self._function_binders(head, local), protected, depth + 1)
            inputs = arity(head, [])
            if result.arity is not None:
                inputs = inputs.followed_by(result.arity)
            return replace(result, arity=inputs)
        inputs = self._alias_inputs(rhs, local)
        predicate = bool(self._unapplied(rhs, local)) or self.proposition(rhs, local, depth)
        return Declaration(predicate, protected, arity=inputs)

    def _alias_inputs(self, rhs: list[Token], local: Exports | None) -> Arity | None:
        """An abbreviation of List takes a type. An abbreviation of List Nat does not."""
        if len(rhs) > 96:
            return None
        body = ungroup(rhs)
        if not body or body[0].kind != "ident":
            return None
        pairs = matching_pairs(body)
        args = group_indices(body, pairs, 1, len(body))
        if any(i not in pairs and body[i].kind not in {"ident", "number"} for i in args):
            return None
        name = canonical(body[0].value)
        # A method reference already supplies the receiver.
        if local and first_component(name) in local and name not in local:
            return None
        target = self._head(name, local, len(args))
        if target.arity is None:
            return None
        return target.arity.applied(len(args))

    def proof_alias(self, rhs: list[Token], header: list[Token]) -> bool:
        """A direct reference to an earlier proof may have no explicit type."""
        if len(rhs) == 2 and rhs[0].value == "@":
            rhs = rhs[1:]
        if len(rhs) != 1 or rhs[0].kind != "ident":
            return False
        name = canonical(rhs[0].value)
        return self._head(name, self.binders(header)).witness

    def proposition(
        self, tokens: list[Token], binders: Exports | None = None, depth: int = 0
    ) -> bool:
        if not tokens or depth > 16:
            return False
        tokens = scalar_types(tokens, self._scope_active)
        operators = self.notation.binder_operators(tokens)
        if operators is None:
            return False
        return all(
            self._proposition_result(section, tail, binders, depth)
            for section, tail in result_forms(tokens, operators=operators)
        )

    def _local(self, section: list[Token], binders: Exports | None, depth: int) -> bool:
        parts = (
            applied_lambda(section, self.notation.argument)
            if section[0].value == "("
            else let_parts(section)
        )
        if parts is None:
            return False
        name, header, typ, value, body = parts
        if not name:
            return self.proposition(body, binders, depth + 1)
        declaration = (
            self._declared(typ, header, binders=binders)
            if typ
            else self.inferred(value, binders, depth=depth + 1)
        )
        inner = (binders or {}).copy()
        inner[name] = declaration
        return self.proposition(body, inner, depth + 1)

    def _proposition_result(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
        if not tail or tail == ["Prop"]:
            return False
        if hoare_triple(section):
            return True
        if tail[0] in LOCAL_BINDINGS:
            return self._local(section, binders, depth)
        relations = relations_in(tail)
        decision = self.notation.classify(section, tail, relations)
        if isinstance(decision, Product):
            return self._product(decision.arguments(section), binders, depth)
        if decision is not None:
            return decision
        if relations or self._standard_relation(tail):
            return True
        if tail[0] == "(":
            if tail[1:2] == ["."]:
                return self._method_result(section, binders)
            return self._local(section, binders, depth)
        return self._application(section, tail, binders, depth)

    def _standard_relation(self, tail: list[str]) -> bool:
        """Recognize standard order and assertion notation only in their scopes."""
        if "⊑" in tail:
            return self._scope_active("Lean.Order.")
        if "⊢" not in tail or not self._scope_active("Std.Do."):
            return False
        return any(a == "⊢" and b == "ₛ" for a, b in zip(tail, tail[1:], strict=False))

    def _scope_active(self, prefix: str) -> bool:
        return canonical(self.namespace).startswith(prefix) or prefix in self.opened.scopes()

    def _method_result(self, section: list[Token], binders: Exports | None) -> bool:
        """Recognize (f x).test when both the result type and the method are known."""
        end = matching_pairs(section).get(0, len(section))
        if end < 2 or end + 2 >= len(section) or section[1].kind != "ident":
            return False
        receiver = self._head(projection_name(section[1:end]), binders)
        field = projection_name(section[end + 2 :])
        return self._project(receiver, field).predicate

    def _head(self, name: str, binders: Exports | None, supplied: int | None = None) -> Declaration:
        if binders and name in binders:
            return binders[name]
        first = first_component(name)
        if first != name:
            source = binders.get(first) if binders else None
            if not source and first in self.variables:
                source = self.variables[first][-1].declaration
            if source and source.receiver_type:
                return self._project(source, name[len(first) + 1 :])
        return self._resolve(name, supplied)

    def _target_relation(self, arg: list[Token], binders: Exports | None, depth: int) -> bool:
        if not arg:
            return False
        if self._unapplied(arg, binders):
            return True
        for i in outer_indices(arg):
            if arg[i].value == ":":
                return is_predicate_type(arg[i + 1 :])
            if arg[i].value in FUN_ARROWS and arg[0].value in {"fun", "λ"}:
                return self.proposition(arg[i + 1 :], binders, depth + 1)
        return self.proposition(arg, binders, depth + 1)

    def _product(self, domains: list[list[Token]], binders: Exports | None, depth: int) -> bool:
        """PProd has sort max u v. Both domains must be propositions to erase its value."""
        return len(domains) == 2 and all(
            self.proposition(domain, binders, depth + 1) for domain in domains
        )

    def _call_head(
        self, section: list[Token], tail: list[str], binders: Exports | None
    ) -> Declaration:
        # A dot call may have supplied the receiver. For ordinary calls,
        # use arity to distinguish opened data types and predicates.
        name = projection_name(section[1:] if tail[0] == "@" and len(tail) > 1 else section)
        supplied = None if tail[0] == "@" or "." in tail else len(tail) - 1
        return self._head(name, binders, supplied)

    def _application(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
        if tail[-2:] in ([":", "_root_.Bool"], [":", "Prop"]):
            return True
        if tail[-2:] == [":", "Bool"]:
            return self.bool_visible(binders)
        decl = self._call_head(section, tail, binders)
        if decl.polymorphic_product:
            return self._product(self.notation.product_domains(section), binders, depth)
        if decl.parameter is None:
            if decl.predicate and len(section) == 1 and self._unapplied(section, binders):
                return False
            return decl.predicate
        if decl.parameter.relation:
            arg = type_argument(section, decl.parameter)
            return self._target_relation(arg, binders, depth)
        return specialized(section, decl.parameter, self.bool_visible(binders))

"""Conservative source recognition of common proof types, without evaluating a project."""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .application_terms import applied_lambda, piped_lambda, placeholder
from .collection_elements import callable_elements, collection_alias
from .collection_types import collection_value
from .constructor_types import data_product, type_abbreviation
from .cslib_syntax import judgment
from .domain_names import DOMAIN_LIMIT, shadows_type
from .identifiers import canonical
from .input_roles import result_bindings
from .mapped_aliases import settled
from .model import Token
from .names import Arity, Declaration, Exports, Parameters, Registration, Shape
from .notation import scalar_types
from .open_scope import standard_bool
from .parameters import (
    complete_binders,
    declared_inputs,
    parameters,
    register_variables,
    type_section,
    with_type_arguments,
)
from .precedence import Product, relations_in
from .section_vars import SectionSlots
from .specialization import arity, declared_result, lambda_parts, specialized, type_argument
from .stored_results import inferred_result, with_parameters
from .syntax import FUN_ARROWS, LOCAL_BINDINGS, TYPES, VALUES, Command, Scope, outer_indices
from .type_terms import (
    ARROWS,
    Binding,
    hoare_triple,
    is_predicate_type,
    known_result,
    let_parts,
    local_binding,
    result_forms,
    subtype_carrier,
    typed_binders,
    ungroup,
)
from .typed_aliases import alias_signature, applied_local
from .value_scope import DATA_TYPES, ValueScope


@dataclass
class PropNames(ValueScope):
    section_slots: SectionSlots = field(default_factory=SectionSlots)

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
        alias = self._head(name, binders)
        if not (alias.predicate_domain or alias.function_domain) or (
            header and shadows_type(header, name)
        ):
            return decl
        if alias.predicate_domain is not None:
            return replace(decl, predicate=True, arity=alias.predicate_domain)
        # A value of a named function type can receive methods before application.
        return replace(decl, inputs=alias.function_domain)

    def binding(
        self, typ: list[Token], binders: Exports, header: list[Token] | None = None
    ) -> Declaration:
        """Remember a simple nominal type for later dot notation."""
        decl = self._declared(typ, header, binders=binders)
        if decl.predicate and not decl.arity and len(typ) > 1:
            decl = replace(decl, arity=arity([], typ))
        result = self._receiver(self._collection(typ, decl, binders), typ)
        result = callable_elements(self, ungroup(typ), binders, result, header)
        # A supplied family such as (Payload : Prop → Type) returns a
        # data type after its last argument, whatever its local name.
        if result.receiver_type == "_root_.Type" and len(typ) > 1:
            return replace(result, data_family=True, arity=arity(header or [], typ))
        return result

    def typed_value(
        self, typ: list[Token], local: Exports, header: list[Token] | None = None
    ) -> Declaration:
        """A parameter can itself be a proof function, including its argument count."""
        value = self.binding(typ, local, header)
        if self.proposition(typ, local):
            return replace(value, witness=True, arity=arity(header or [], typ))
        # A parameter may return another callable type. Count its own
        # inputs separately when reading either short or long applications.
        if header or (
            value.receiver_type and not value.arity and any(t.value in ARROWS for t in typ)
        ):
            return replace(value, arity=arity(header or [], typ))
        return value

    def binders(
        self, tokens: list[Token], outer: Exports | None = None, *, evidence: bool = False
    ) -> Exports:
        result = dict(outer or {})
        previous = None
        predicate = Declaration(False)
        for name, typ in typed_binders(tokens):
            if typ is not previous:
                predicate = self.typed_value(typ, result) if evidence else self.binding(typ, result)
                previous = typ
            result[canonical(name)] = predicate
        return result

    def helper_binders(self, head: list[Token], outer: Exports) -> Exports:
        """A local function checks its own signature before inferring its result."""
        if not head:
            return outer
        local = self.binders(head, outer, evidence=True)
        complete_binders(self, head, local, shadow=True)
        return local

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

    def data_family(self, name: str) -> Declaration | None:
        """Only a known type constructor or a direct type alias can settle an unknown goal."""
        decl = self._find(name, None)
        return decl if decl and decl.data_family else None

    def role(self, domain: list[Token], local: Exports) -> bool | None:
        """True for evidence, False for known data, None for an unresolved type."""
        term = ungroup(domain)
        while term and (value := self._identity(term, local)):
            domain = value
            term = ungroup(value)
        if self.proposition(domain, local):
            return True
        if len(term) <= 96 and data_product(self, term, local):
            return False
        # A type variable introduced by (α : Type) requires a program
        # value. A bare Sort u can still be Prop and must stay unresolved.
        if self._data_application(term, local) or subtype_carrier(term) is not None:
            return False
        return False if known_result(scalar_types(domain, self._scope_active), DATA_TYPES) else None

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
        self.record_operators(cmd, scope)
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
        if cmd.kind not in {"def", "abbrev", "opaque", "axiom", "constant", "unif_hint"}:
            return ()
        header = cmd.header(typ, body)
        return parameters(
            self, canonical(scope.name(cmd)), header[cmd.parameters_start :], typ, visible, captured
        )

    def _signature(self, cmd: Command, sig: Registration) -> Declaration:
        header = cmd.header(sig.typ, sig.body)
        # Init.NotationExtra expands a named hint to a definition of a
        # predicate. A later term inhabiting that predicate is a proof.
        decl = Declaration(True) if cmd.kind == "unif_hint" else self._result_type(cmd, sig, header)
        slots = sig.inputs
        if cmd.kind in TYPES and decl.predicate:
            slots = type_section(self, cmd, header[cmd.parameters_start :], sig.typ, sig.record)
        if cmd.kind in VALUES:
            head = header[cmd.parameters_start :]
            rhs = cmd.tokens[sig.body : sig.body + 33]
            decl = with_type_arguments(decl, self, head, sig.typ, rhs, slots)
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
            local = self._function_binders(header[cmd.parameters_start :])
            rhs = cmd.tokens[body:]
            decl = self._collection(rhs, self.inferred(rhs, local, protected), local)
            decl = inferred_result(self, local, rhs, decl, header[cmd.parameters_start :])
        elif (
            cmd.kind == "abbrev"
            and len(header) == cmd.parameters_start
            and typ
            and typ[0].value in {"Type", "Sort"}
        ):
            decl = alias_signature(self, cmd.tokens[body:], decl)
        return settled(decl)

    def register(self, cmd: Command, scope: Scope, sig: Registration) -> None:
        typ, body, record = sig.typ, sig.body, sig.record
        decl = self._signature(cmd, sig)
        name = canonical(scope.name(cmd))
        if sig.inputs:
            decl = with_parameters(self, decl, sig.inputs)
        if cmd.kind in VALUES:
            decl = self._receiver(decl, typ)
            decl = callable_elements(self, ungroup(typ), {}, decl)
        if standard_bool(cmd, name, body):
            decl = replace(decl, builtin_bool=True)
        if record.shape:
            decl = replace(decl, shape=record.shape)
        if sig.witness:
            header = cmd.header(typ, body)[cmd.parameters_start :]
            roles = parameters(self, name, header, typ, [], set())
            decl = replace(decl, witness=True, witness_inputs=roles)
        if not decl.predicate and (cmd.kind in TYPES or decl.receiver_type == "_root_.Type"):
            decl = replace(decl, data_family=True)
        if cmd.kind == "abbrev" and not sig.inputs:
            decl = self._family_alias(cmd.tokens[body:], decl)
            decl = collection_alias(self, cmd.tokens[body:], decl)
            local = self._function_binders(cmd.header(typ, body)[cmd.parameters_start :])
            decl = type_abbreviation(self, decl, typ, cmd.tokens[body:], local)
        self.names.register(name, decl, record.projections, scope.exposed(cmd))

    def binding_result(
        self, parts: Binding, binders: Exports | None, depth: int
    ) -> tuple[list[Token], Exports | None]:
        """The final expression sees the local name. Its initializer does not."""
        name, header, typ, value, body = parts
        if not name:
            return body, binders
        inner = dict(binders or {})
        if typ:
            inner[name] = self.binding(typ, inner, header)
        else:
            inner[name] = self.inferred(value, binders, depth=depth + 1)
        return body, inner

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
        if depth < 16 and (binding := local_binding(rhs)):
            body, inner = self.binding_result(binding, local, depth)
            return self.inferred(body, inner, protected, depth + 1)
        if collection := collection_value(self, rhs, local, self.binding):
            return replace(collection, protected=protected, arity=collection.arity or Arity(0, 0))
        if called := applied_local(self, rhs, local):
            return replace(called, protected=protected, arity=Arity(0, 0))
        return self._inferred_alias(rhs, local, protected, depth)

    def _inferred_alias(
        self, rhs: list[Token], local: Exports | None, protected: bool, depth: int
    ) -> Declaration:
        inputs, data, receiver = self._alias_inputs(rhs, local)
        predicate = bool(self._unapplied(rhs, local)) or self.proposition(rhs, local, depth)
        return Declaration(
            predicate,
            protected,
            arity=inputs,
            data_family=data and not predicate,
            receiver_type=receiver if not predicate else "",
        )

    def proposition(
        self, tokens: list[Token], binders: Exports | None = None, depth: int = 0
    ) -> bool:
        if not tokens or depth > 16:
            return False
        tokens = scalar_types(tokens, self._scope_active)
        binders = self._membership(tokens, result_bindings(self, tokens, binders))
        operators = self.notation.binder_operators(tokens)
        if operators is None:
            return False
        return all(
            self._proposition_result(section, tail, binders, depth)
            for section, tail in result_forms(tokens, operators=operators)
        )

    def _local(self, section: list[Token], binders: Exports | None, depth: int) -> bool:
        if section[0].value == "open":
            scope, value = self.opened_value(section)
            return scope is not self and scope.proposition(value, binders, depth + 1)
        if section[0].value == "(":
            return self._applied_type(section, binders, depth)
        if not (parts := let_parts(section)):
            return False
        body, scope_types = self.binding_result(parts, binders, depth)
        return self.proposition(body, scope_types, depth + 1)

    def _applied_type(self, section: list[Token], binders: Exports | None, depth: int) -> bool:
        """Read consecutive lambda applications in a bounded signature iteratively.

        Actual arguments belong to the caller. A parameter annotation
        sees only the preceding binders, even when a name is reused.
        """
        term = section
        while invocation := applied_lambda(term, self.notation.argument):
            arguments, body = invocation
            inner = dict(binders or {})
            for name, typ, value in arguments:
                inner[name] = (
                    self.binding(typ, inner)
                    if typ and not placeholder(typ)
                    else self.inferred(value, binders, depth=depth + 1)
                )
            binders = inner
            term = ungroup(body)
            if len(section) > DOMAIN_LIMIT:
                break
        return term is not section and self.proposition(term, binders, depth + 1)

    def _proposition_result(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
        if not tail or tail == ["Prop"]:
            return False
        if hoare_triple(section):
            return True
        if tail[0] in LOCAL_BINDINGS | {"open"}:
            return self._local(section, binders, depth)
        relations = relations_in(tail)
        decision = self.notation.classify(section, tail, relations)
        if isinstance(decision, Product):
            return self._product(decision.arguments(section), binders, depth)
        if decision is not None:
            return decision or judgment(
                self, section, tail, lambda terms: self.proposition(terms, binders, depth + 1)
            )
        if relations or self._standard_relation(tail):
            return True
        return self._result_call(section, tail, binders, depth)

    def _result_call(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
        if tail[-2:] in ([":", "_root_.Bool"], [":", "Prop"]):
            return True
        if tail[-2:] == [":", "Bool"]:
            return self.bool_visible(binders)
        if forwarded := self._identity(section, binders):
            return self.proposition(forwarded, binders, depth + 1)
        if (
            {"|>", "<|", "$"}.intersection(tail)
            and not self.notation.defines("|")
            and (projected := piped_lambda(section))
        ):
            return self.proposition(projected, binders, depth + 1)
        predicate = self._method_result(section, binders)
        if predicate is None:
            predicate = self._pipeline(section, tail, binders)
        if predicate is not None:
            return predicate
        if tail[0] == "(":
            return self._local(section, binders, depth)
        return self._application(section, tail, binders, depth)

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

    def _application(
        self, section: list[Token], tail: list[str], binders: Exports | None, depth: int
    ) -> bool:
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

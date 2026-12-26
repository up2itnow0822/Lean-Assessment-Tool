"""Recognize a proof-valued helper inside a parameter type, before scoring links.

For keep {α : Sort u} (a : α) : α, keep paid in an equality is itself
a proof when paid is evidence. With an amount it is part of the program.
A function into Prop constructs a proposition. Its call stays visible.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .application_terms import Inputs, applied_lambda
from .case_terms import Arm, alternatives
from .case_values import introductions, projected, subject
from .collection_callbacks import accepts_element, element_parameter
from .identifiers import canonical, first_component
from .input_roles import lambda_binders
from .local_terms import proof_value
from .mapped_calls import identity_value
from .model import Span, Token
from .names import Declaration, Exports, Parameter, Parameters, TypeArguments
from .nested import Nested
from .recursor_inputs import elimination
from .signature_containers import Receiver, container_call, receiver_for, selected_function
from .signature_context import (
    DATA_RELATIONS,
    callback_locals,
    consumed,
    field_arguments,
    mark_hole,
    primitive_inputs,
    remember_receiver,
    term_span,
    type_input,
)
from .signature_functions import (
    access_inputs,
    grouped,
    parameters,
    returned_inputs,
    saved_call,
    typed_callback,
    with_inputs,
)
from .signature_roles import bound_value, shared_roles
from .signature_terms import (
    Binders,
    Call,
    Equation,
    annotated,
    application,
    comparison,
    conditions,
    equations,
    inspected,
    pieces,
    tactic_bodies,
)
from .specialization import lambda_parts
from .type_arguments import matched_operands, partition_arguments, result_operands, signature_of
from .type_terms import Binding, local_binding, typed_binders


@dataclass
class OperandReader:
    """Classify complete values before counting the calls nested in them.

    A proof can contain numeric arguments. Exclusion of its whole span
    takes precedence over every data input below that span.
    """

    n: Nested
    local: Exports
    roles: dict[Span, bool] = field(default_factory=dict)
    origins: dict[int, tuple[Declaration, OperandReader, list[Token]]] = field(default_factory=dict)
    visited: set[tuple[Span, bool]] = field(default_factory=set)
    elements: dict[int, Declaration] = field(default_factory=dict)
    # In implementations, collect facts only inside a recognized callback
    # or arguments of a method or a function returned by a lookup.
    focus: set[int] | None = None

    def _remember(self, decl: Declaration, value: list[Token]) -> Declaration:
        """Give this binding its own identity even when its type is shared."""
        if not value:
            return decl
        local = replace(decl)
        self.origins[id(local)] = local, self, value
        return local

    def _revisit(self, term: list[Token], required: bool, depth: int) -> None:
        """The call may be the first place that fixes its argument's type."""
        if len(term) != 1 or term[0].kind != "ident":
            return
        decl = self.local.get(canonical(term[0].value))
        if not decl or not (item := self.origins.get(id(decl))):
            return
        _, origin, value = item
        key = term_span(value), required
        if key not in self.visited:
            self.visited.add(key)
            origin.read(value, required, depth + 1)

    def hide(self, tokens: list[Token]) -> None:
        if tokens and self.focus is None and not self.n.semantic.version:
            self.n.spans.append(term_span(tokens))

    def _binding(self, binding: Binding, depth: int) -> OperandReader:
        name, header, typ, value, _ = binding
        scope = self.n.props
        inner = scope.helper_binders(header, self.local)
        role = scope.role(typ, inner) if typ else None
        rhs = replace(self, local=inner).read(value, role, depth)
        decl = bound_value(binding, scope, inner)
        if rhs and not typ:
            decl = replace(decl, witness=True)
        if name and not header and role is None:
            decl = self._remember(decl, value)
        env = self.local | {name: decl} if name else self.local
        return replace(self, local=env)

    def _forwarded(
        self, call: Call, sig: TypeArguments | None, required: bool | None, depth: int
    ) -> dict[Span, bool]:
        """Use an explicitly supplied type for each input that returns unchanged."""
        if not sig or not sig.direct_result:
            return {}
        typ = type_input(sig, call)
        role = self.n.props.role(typ, self.local) if typ else None
        return {
            term_span(item): self.read(item, role if role is not None else required, depth)
            for item in result_operands(sig, call.args, call.explicit)
            if item
        }

    def _typed_slots(self, call: Call, sig: TypeArguments) -> dict[Span, bool]:
        """An explicit type argument decides a slot of that exact type."""
        matched = list(matched_operands(sig.slots, call.args, call.explicit))
        types = {
            slot.name: self.n.props.role(arg, self.local) for slot, arg in matched if slot.implicit
        }
        return {
            term_span(arg): role
            for slot, arg in matched
            if not slot.nested and (role := types.get(slot.variable)) is not None
        }

    def _parameters(self, call: Call, decl: Declaration) -> Parameters:
        # In (s.slice a b h).Pos the receiver is already supplied. Counting
        # it again would hide the dot and keep h in a program signature.
        slots = parameters(self.n.props, self.local, call.name, decl) or primitive_inputs(
            call, decl
        )
        return returned_inputs(self.n.props, self.local, slots, call)

    def _arguments(
        self, slots: Parameters, call: Call, receiver: Receiver | None = None
    ) -> list[tuple[Parameter, list[Token]]]:
        matched = list(matched_operands(slots, call.args, call.explicit))
        if self.focus is None:
            field_arguments(self.n, matched)
        if accepts_element(slots):
            self._bind_element(call, receiver, slots, matched)
        else:
            self._focus_arguments(call, receiver, slots, matched)
        return matched

    def _bind_element(
        self,
        call: Call,
        receiver: Receiver | None,
        slots: Parameters,
        matched: list[tuple[Parameter, list[Token]]],
    ) -> None:
        scope = self.n.props
        source = receiver or receiver_for(scope, self.local, call.name, slots, [])
        if item := element_parameter(scope, self.local, matched, source):
            site, fields = item
            self.elements[site.start] = fields
            if self.focus is not None:
                self.focus.update(arg[0].start for _, arg in matched if arg)

    def _focus_arguments(
        self,
        call: Call,
        receiver: Receiver | None,
        slots: Parameters,
        matched: list[tuple[Parameter, list[Token]]],
    ) -> None:
        if self.focus is None:
            return
        root = first_component(call.name)
        if selected_function(slots):
            self.focus.update(arg[0].start for _, arg in matched if arg)
        elif receiver or (call.name != root and root in self.local):
            # A local pattern or immediately applied lambda may establish
            # a more specific receiver than the outer declaration.
            self.focus.update(arg[0].start for slot, arg in matched if arg and slot.proof)

    def _indirect(
        self,
        call: Call,
        decl: Declaration,
        sig: TypeArguments | None,
        forwarded: dict[Span, bool],
        depth: int,
    ) -> None:
        """A container's element can be a proof even when the container is data.

        Core signatures describe generic slots even when no project parameter
        list is available. A nested call still has its own local signature.
        """
        roles = {
            term_span(arg): slot.proof
            for slot, arg in self._arguments(self._parameters(call, decl), call)
        }
        if sig:
            roles.update(self._typed_slots(call, sig))
        named, positional = partition_arguments(call.args)
        for arg in (*positional, *named.values()):
            if term_span(arg) not in forwarded and (len(arg) > 1 or term_span(arg) in roles or sig):
                self.read(arg, roles.get(term_span(arg)), depth)

    def _identity(self, call: Call, depth: int) -> bool:
        """For id f arg the type of f determines whether arg is a proof."""
        scope = self.n.props
        pair = identity_value(scope, self.local, call)
        if not pair or not pair[1]:
            return False
        target = saved_call(scope, self.local, pair[0]).signature
        if not target:
            return False
        self.read(pair[0], None, depth + 1)
        for slot, arg in matched_operands(target.inputs, pair[1], False):
            self.read(arg, slot.proof, depth + 1)
        return True

    def _call(self, term: list[Token], call: Call, required: bool | None, depth: int) -> bool:
        scope = self.n.props
        if scope.proof_alias(term, self.local) or proof_value(term, scope, self.local):
            return True
        if not call.args:
            return False
        if rec := elimination(scope, self.local, call, required):
            for item in rec.operands:
                replace(self, local=item.local).read(item.value, item.role, depth)
            return rec.proof
        if self._identity(call, depth):
            return False
        decl = scope._head(call.name, self.local)
        sig = signature_of(call.name, decl) if call.name not in self.local else decl.type_arguments
        forwarded = self._forwarded(call, sig, required, depth)
        if any(forwarded.values()):
            return True
        if call.name not in {"by", "fun", "λ", "match", "do"}:
            self._indirect(call, decl, sig, forwarded, depth)
        return False

    def _lambda(self, params: Inputs, depth: int) -> OperandReader:
        """Read arguments in the caller, parameter annotations in binder order."""
        scope = self.n.props
        env = self.local.copy()
        for name, typ, value in params:
            role = scope.role(typ, env) if typ else None
            proof = self.read(value, role, depth)
            if not name:
                continue
            if typ:
                decl = typed_callback(scope, typ, env)
            else:
                item = subject(scope, self.local, value)
                decl = with_inputs(scope, item, self.local, [], value)
            if role is None:
                decl = self._remember(decl, value)
            env[name] = replace(decl, witness=True) if proof else decl
        return replace(self, local=env)

    def _alternatives(self, cases: list[Arm], required: bool | None, depth: int) -> bool:
        # Visit every branch even when an earlier one already returned data.
        results = []
        for arm in cases:
            local = self.local | introductions(arm, self.n.props, self.local)
            results.append(replace(self, local=local).read(arm.result, required, depth))
        return bool(results) and all(results)

    def _callback(self, term: list[Token]) -> tuple[OperandReader, list[Token]] | None:
        if (
            term
            and term[0].value in {"fun", "λ"}
            and (parts := lambda_parts(term))
            and (fields := lambda_binders(parts[0]))
        ):
            # A function expected to produce data, such as the step in a fold,
            # returns data after all its parameters. Read that result in scope.
            env = callback_locals(self.n.props, self.local, self.elements, fields, parts[0])
            return replace(self, local=env), parts[1]
        return None

    def _inspect(self, term: list[Token], required: bool | None, depth: int) -> bool:
        if required is False and self.focus is None:
            mark_hole(term, self.n)
        if cases := list(alternatives(term)):
            for item, role in inspected(term, cases):
                self.read(item, role, depth)
            return self._alternatives(cases, required, depth)
        if local := local_binding(term):
            return self._binding(local, depth).read(local[-1], required, depth)
        if callback := self._callback(term):
            inner, body = callback
            return inner.read(body, required, depth)
        if applied := applied_lambda(term, self.n.props.notation.argument):
            params, body = applied
            return self._lambda(params, depth).read(body, required, depth)
        if term and term[0].value == "by":
            return self._tactic(term, required, depth)
        return self._expression(term, required, depth)

    def _tactic(self, term: list[Token], required: bool | None, depth: int) -> bool:
        parts = list(tactic_bodies(term))
        if not parts:
            return self._expression(term, required, depth)
        for part in parts:
            child = self
            for binding in part.bindings:
                child = child._binding(binding, depth)
            if not part.alternative:
                return child.read(part.term, required, depth)
            # A source scan cannot choose the tactic that succeeded. Known
            # arguments inside each alternative still have their own roles.
            child.read(part.term, None, depth)
        return False

    def _grouped(self, term: list[Token], depth: int) -> bool:
        item = grouped(self.n.props, self.local, term)
        if not item or not item.value.signature:
            return False
        self.read(item.term, None, depth + 1)
        for slot, arg in matched_operands(item.value.signature.inputs, item.args, item.explicit):
            self.read(arg, slot.proof, depth + 1)
        return True

    def _access(self, term: list[Token], depth: int) -> bool:
        if inner := consumed(self.n.props, term):
            self.read(inner, False, depth)
            return True
        if access := container_call(self.n.props, self.local, term, self.n.receiver_bindings):
            self.read(access.receiver.term, False, depth)
            slots = access_inputs(self.n.props, self.local, access)
            for slot, arg in self._arguments(slots, Call("", access.args, False), access.receiver):
                self.read(arg, slot.proof, depth)
            return True
        return False

    def _expression(self, term: list[Token], required: bool | None, depth: int) -> bool:
        if (field := projected(self.n.props, self.local, term)) and field.witness:
            return True
        if parts := list(conditions(term)):
            for condition in parts:
                self.read(condition, False, depth)
            return False
        if eq := comparison(term):
            self._relation_terms(eq, depth)
            return False
        # A method on the left of an operator only owns that operand.
        if units := list(pieces(term)):
            for value, role in units:
                self.read(value, role, depth)
            return False
        if self._access(term, depth) or self._grouped(term, depth):
            return False
        if call := application(term):
            return self._call(term, call, required, depth)
        return False

    def read(self, tokens: list[Token], required: bool | None = None, depth: int = 0) -> bool:
        if not tokens or depth >= 24:
            return False
        if self.focus and tokens[0].start in self.focus:
            return replace(self, focus=None)._term(tokens, required, depth)
        return self._term(tokens, required, depth)

    def _term(self, tokens: list[Token], required: bool | None, depth: int) -> bool:
        term, typ = annotated(tokens)
        remember_receiver(self.n.props, self.local, self.n.receiver_bindings, term)
        if required is None:
            required = self.roles.get(term_span(tokens))
        if typ and (role := self.n.props.role(typ, self.local)) is not None:
            required = role
        if required is not None and self.origins:
            self._revisit(term, required, depth)
        proof = required is True or self._inspect(term, required, depth + 1)
        if proof and required is not False:
            self.hide(tokens)
            return True
        return False

    def _bound(self, binders: Binders) -> OperandReader:
        if not binders:
            return self
        visible = replace(self, local=dict(self.local))
        for binder in binders:
            if isinstance(binder, Arm):
                visible.local.update(introductions(binder, self.n.props, visible.local))
                continue
            if local := local_binding(binder):
                visible = visible._binding(local, 1)
                continue
            for name, typ in typed_binders(binder, bare=True):
                visible.local[canonical(name)] = typed_callback(self.n.props, typ, visible.local)
        return visible

    def _relation(self, call: Call) -> bool:
        if call.name.removeprefix("_root_.") not in DATA_RELATIONS:
            return False
        if first_component(call.name) in self.local or self.n.props._visible(call.name):
            return False
        named, positional = partition_arguments(call.args)
        for value in (*positional, *named.values()):
            self.read(value, False)
        return True

    def domain(self, domain: list[Token]) -> None:
        for eq in equations(domain):
            visible = self._bound(eq.binders)
            if eq.call and visible._relation(eq.call):
                continue
            if eq.call:
                # An index may be a program call with proof inputs even in
                # a complete signature. The type constructor sets their roles.
                visible._call(eq.terms[0], eq.call, None, 0)
                continue
            visible._relation_terms(eq, 0)

    def _relation_terms(self, eq: Equation, depth: int) -> None:
        if eq.relation and not self.n.props.notation.defines(eq.relation):
            for term in eq.terms:
                self.read(term, False, depth)
        else:
            self._compare(eq, depth)

    def _compare(self, eq: Equation, depth: int = 0) -> None:
        shared = self.n.props.role(eq.domain, self.local) if eq.domain and eq.homogeneous else None
        visible = replace(self, roles=shared_roles(eq, self.n.props, self.local))
        results = [visible.read(term, shared, depth) for term in eq.terms]
        # Both sides of Eq or Ne inhabit the same type. HEq allows two
        # different types, so a known proof cannot decide its other side.
        if eq.homogeneous and any(results):
            for term in eq.terms:
                self.hide(term)

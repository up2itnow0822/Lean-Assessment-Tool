"""Follow a collection element through the function that maps it."""

from __future__ import annotations

from dataclasses import dataclass, replace

from .application_terms import (
    Call,
    Inputs,
    actuals,
    application,
    applied_lambda,
    atomic_arguments,
    atoms,
)
from .call_values import Value
from .case_terms import Arm, arms, bound_labels, separate
from .domain_names import DOMAIN_LIMIT
from .forwarded_inputs import infer_lambda
from .identifiers import canonical
from .input_roles import explicit_inputs, lambda_binders, local_inputs
from .library import LIBRARY
from .mapped_calls import (
    apply_inputs,
    common_inputs,
    declared_inputs,
    forwarded,
)
from .mapped_wrappers import empty, matched_item, piped_method, projected_item, standard, unwrapped
from .model import Token
from .names import Declaration, Exports, Parameters, Signature
from .sequence_literals import opener
from .signature_terms import annotated, tactic_result
from .specialization import lambda_parts
from .type_arguments import matched_operands, signature_of
from .type_terms import CONTAINERS, Binding, local_binding, matching_pairs, ungroup
from .typed_aliases import callable_inputs
from .value_scope import ValueScope, complete_application

TRANSFORMS = {
    id(decl): ("_root_." + owner, wrapper)
    for owner in CONTAINERS
    for name, wrapper in (("map", ""), ("filterMap", "Option"), ("flatMap", owner), ("bind", owner))
    if (decl := LIBRARY.declarations.get(owner + "." + name)) and decl.inputs
}


TRANSFORM_NAMES = {
    id(decl): name for name, decl in LIBRARY.declarations.items() if id(decl) in TRANSFORMS
}


def _unary_input(call: Call, method: Declaration) -> list[Token] | None:
    if method.receiver_type and not method.components and len(call.args) == 1 and not call.explicit:
        return call.args[0]
    return None


def receiver_mapper(
    scope: ValueScope,
    local: Exports,
    call: Call,
    method: Declaration,
    owner: Declaration | None,
) -> tuple[list[Token], list[Token]] | None:
    """Resolve the receiver and any type-changing mapper separately."""
    slots = scope.call(call.name, local) if owner is None else scope.method(owner, call.name)
    if not slots:
        value = _unary_input(call, method)
        return (value, []) if value else None
    if not complete_application(slots, call.args, call.explicit):
        return None
    matched = list(matched_operands(slots, call.args, call.explicit))
    value = next((arg for p, arg in matched if p.receiver), [])
    if method.element_result:
        return value, []
    mapper = next((arg for p, arg in matched if not p.implicit and not p.receiver), [])
    return (value, mapper) if mapper else None


@dataclass(frozen=True, slots=True)
class Mapping:
    """Follow one map operation. None means its element has already been supplied.

    The input can be an ordinary value with no known function arguments.
    That case is distinct from a mapper which has already consumed its input.
    """

    scope: ValueScope
    local: Exports
    element: Parameters | None
    wrapper: str = ""

    def _value(self) -> Mapping:
        return replace(self, element=None, wrapper="")

    def read(self, tokens: list[Token], depth: int = 0) -> Parameters:
        if not tokens or len(tokens) > DOMAIN_LIMIT or depth >= 16:
            return ()
        term, typ = annotated(tokens)
        if typ and not self.wrapper and (slots := declared_inputs(self.scope, self.local, typ)):
            return slots if self.element is None else slots[1:]
        if parts := lambda_parts(term):
            return self._lambda(parts, depth + 1)
        if binding := local_binding(term):
            return self._binding(binding, depth + 1)
        if (tactic := tactic_result(term)) and not tactic[0]:
            return self.read(tactic[1], depth + 1)
        return self._expression(term, depth + 1)

    def _binding(self, binding: Binding, depth: int) -> Parameters:
        name, header, typ, rhs, body = binding
        if not name:
            return ()
        if header:
            if not (params := explicit_inputs(self.scope, header, self.local)):
                return ()
            inputs, visible = params
            result = replace(self, local=visible)._saved(typ, rhs, depth)
            value = Declaration(False, inputs=inputs + result.inputs)
        elif len(body) == 1 and canonical(body[0].value) == name and not typ:
            return self.read(rhs, depth)
        else:
            value = self._saved(typ, rhs, depth)
        inner = self.local | {name: value}
        return replace(self, local=inner).read(body, depth)

    def _saved(self, typ: list[Token], rhs: list[Token], depth: int) -> Declaration:
        """A saved mapper can return an item with its own parameter order."""
        slots = (
            declared_inputs(self.scope, self.local, typ) if typ else self._value().read(rhs, depth)
        )
        value = Declaration(False, inputs=slots)
        if not typ and len(bare := ungroup(rhs)) == 1 and bare[0].kind == "ident":
            key = canonical(bare[0].value)
            decl = self.scope._head(key, self.local)
            sig = decl.type_arguments if key in self.local else signature_of(key, decl)
            if decl.result_element_inputs:
                value = replace(decl, inputs=slots)
            elif sig:
                value = replace(value, type_arguments=sig)
        return value

    def _lambda(self, parts: tuple[list[Token], list[Token]], depth: int) -> Parameters:
        head, body = parts
        fields = lambda_binders(head)
        if not fields:
            return ()
        local = self.local
        if self.element is not None:
            name, domain = fields.pop(0)
            items = declared_inputs(self.scope, local, domain) if domain else self.element
            if name != "_":
                local = local | {name: Declaration(False, inputs=items)}
        result = replace(self, local=local, element=None)
        if not fields:
            return result.read(body, depth)
        while nested := lambda_parts(body):
            if not (additional := lambda_binders(nested[0])):
                return ()
            fields.extend(additional)
            body = nested[1]
        slots, visible = local_inputs(self.scope, fields, local)
        callee = replace(result, local=visible)._callee
        return infer_lambda(self.scope, visible, slots, body, callee, depth)

    def _callee(self, parts: list[list[Token]], depth: int) -> Value:
        first = parts.pop(0)
        if len(first) == 1 and first[0].kind == "ident":
            decl = self.scope._head(canonical(first[0].value), self.local)
            slots = callable_inputs(self.scope, decl)
        else:
            slots = self._value().read(first, depth)
        return Value(Signature(slots)) if slots else Value()

    def _expression(self, term: list[Token], depth: int) -> Parameters:
        if not term:
            return ()
        choices = list(arms(term))
        if choices:
            return self._arms(choices, depth)
        if (mapped := self._stage(term, depth)) is not None:
            return mapped
        if term[0].value == "(" and (group := self._group(term, depth)) is not None:
            return group
        if (
            self.wrapper
            and self.element is None
            and (items := unwrapped(self.scope, self.local, term, self.wrapper))
        ):
            return common_inputs([self._value().read(item, depth) for item in items])
        if self._composition(term):
            return self._composed(term, depth)
        if not (call := application(term)):
            return ()
        return self._call(call, depth)

    def _stage(self, term: list[Token], depth: int) -> Parameters | None:
        """A wrapper can map a literal directly or receive it through a pipe."""
        if not self.wrapper or self.element is not None:
            return None
        pairs = matching_pairs(term)
        if pipe := piped_method(self.scope, term, pairs):
            return self._nested_map(term[:pipe] + term[pipe + 1 :], pipe - 1, depth)
        start = opener(term)
        end = pairs.get(start, len(term))
        if term[start].value == "[" and end + 2 < len(term) and term[end + 1].value == ".":
            return self._nested_map(term, end, depth)
        return None

    def _group(self, term: list[Token], depth: int) -> Parameters | None:
        end = matching_pairs(term).get(0, len(term))
        if end + 1 >= len(term):
            return None
        inner = ungroup(term[: end + 1])
        if term[end + 1].value == ".":
            if end + 3 == len(term):
                item = projected_item(self.scope, term, inner, self.wrapper)
                return self.read(item, depth)
            return self._nested_map(term, end, depth)
        if fn := applied_lambda(term, self.scope.notation.argument):
            return self._apply(fn, depth)
        args = atoms(term[end + 1 :])
        if not inner or not atomic_arguments(args):
            return None
        if self.element is not None and (parts := lambda_parts(inner)):
            return self._partial(parts, args, depth)
        if not self.wrapper and inner[0].value in {"if", "match", "let", "show", "by"}:
            return self._supplied(self._value().read(inner, depth), Call("", args, False))
        return None

    def _nested_map(self, term: list[Token], end: int, depth: int) -> Parameters:
        """A bind callback can map the functions in the collection it returns."""
        if not self.wrapper or self.element is not None or end + 3 >= len(term):
            return ()
        owner = Declaration(False, receiver_type="_root_." + self.wrapper)
        name = canonical(term[end + 2].value)
        method = self.scope._project(owner, name)
        if not (transform := TRANSFORMS.get(id(method))) or transform[0] != owner.receiver_type:
            return ()
        call = Call(name, atoms(term[end + 3 :]), False)
        if not (args := receiver_mapper(self.scope, self.local, call, method, owner)):
            return ()
        inputs = self.read(term[: end + 1], depth)
        if not inputs:
            return ()
        return replace(self, element=inputs, wrapper=transform[1]).read(args[1], depth)

    def _partial(
        self, parts: tuple[list[Token], list[Token]], args: list[list[Token]], depth: int
    ) -> Parameters:
        """A map can supply the last input left open by a partially applied lambda."""
        fields = lambda_binders(parts[0])
        if len(fields) != len(args) + 1:
            return ()
        name, typ = fields.pop()
        given = list(actuals([key for key, _ in fields], args))
        if len(given) != len(fields) or any(not key for key, _ in given):
            return ()
        visible = dict(self.local)
        for (key, domain), (_, arg) in zip(fields, given, strict=True):
            visible[key] = self._saved(domain, arg, depth)
        slots = declared_inputs(self.scope, visible, typ) if typ else self.element
        visible[name] = Declaration(False, inputs=slots or ())
        return replace(self, local=visible, element=None).read(parts[1], depth)

    def _arms(self, choices: list[Arm], depth: int) -> Parameters:
        possible = []
        for arm in choices:
            locals_ = {canonical(t.value): Declaration(False) for t in bound_labels(arm)}
            if binding := matched_item(self.scope, self.local, arm):
                name, value = binding
                locals_[name] = self._saved([], value, depth)
            inner = replace(self, local=self.local | locals_) if locals_ else self
            if self.wrapper and empty(
                self.scope, inner.local, annotated(arm.result)[0], self.wrapper
            ):
                continue
            possible.append(inner.read(arm.result, depth))
        return common_inputs(possible)

    def _apply(self, fn: tuple[Inputs, list[Token]], depth: int) -> Parameters:
        params, body = fn
        local = dict(self.local)
        for name, typ, arg in params:
            slots = (
                declared_inputs(self.scope, local, typ) if typ else self._value().read(arg, depth)
            )
            local[name] = Declaration(False, inputs=slots)
        return replace(self, local=local).read(body, depth)

    def _composition(self, term: list[Token]) -> bool:
        return any(t.value == "∘" for t in term) and not self.scope.notation.defines("∘")

    def _composed(self, term: list[Token], depth: int) -> Parameters:
        pieces = separate(term, "∘")
        given = self.element
        if len(pieces) == 1:
            end = matching_pairs(term).get(0, len(term))
            if end + 1 >= len(term) or given is not None:
                return ()
            pieces = separate(ungroup(term[: end + 1]), "∘")
            given = self._value().read(term[end + 1 :], depth)
        if given is None or not 2 <= len(pieces) <= 12:
            return ()
        # Only the outermost function must supply the collection wrapper.
        for step in reversed(pieces[1:]):
            given = replace(self, element=given, wrapper="").read(step, depth)
        return replace(self, element=given).read(pieces[0], depth)

    def _wrapped_result(self, call: Call, decl: Declaration) -> Parameters:
        """Read the declared result of an ordinary project mapper."""
        if decl.receiver_type.removeprefix("_root_.") != self.wrapper:
            return ()
        if not decl.result_element_inputs:
            if decl.components and self.element is None and not call.args:
                return decl.components[0].inputs
            return ()
        if self.element is None or _section(call):
            complete = complete_application(decl.inputs, call.args, call.explicit)
        else:
            complete = len(apply_inputs(decl.inputs, call)) == 1
        return decl.result_element_inputs if complete else ()

    def _call(self, call: Call, depth: int) -> Parameters:
        if self.element is not None and not call.args:
            if self.wrapper and standard(self.scope, self.local, call.name, self.wrapper):
                return self.element
            if (
                call.name in {"id", "_root_.id"}
                and self.scope.operation(call.name, self.local) == "id"
            ):
                return self.element
        decl = self.scope._head(call.name, self.local)
        if pair := forwarded(self.scope, self.local, decl, call):
            if not pair[1]:
                return self.read(pair[0], depth)
            if self.wrapper:
                return ()
            return self._supplied(
                self._value().read(pair[0], depth), Call(call.name, pair[1], False)
            )
        if self.wrapper:
            return self._wrapped_result(call, decl)
        return self._supplied(callable_inputs(self.scope, decl), call)

    def _supplied(self, slots: Parameters, call: Call) -> Parameters:
        """Apply written arguments and then the collection's implicit supply."""
        slots = apply_inputs(slots, call)
        if self.element is None or _section(call):
            return slots
        return slots[1:]


def _section(call: Call) -> bool:
    """An explicit placeholder consumes the mapped element at its written position."""
    return sum(len(arg) == 1 and arg[0].value == "·" for arg in call.args) == 1


def mapped_inputs(
    scope: ValueScope, local: Exports, mapper: list[Token], original: Parameters, wrapper: str = ""
) -> Parameters:
    return Mapping(scope, local, original, wrapper).read(mapper)

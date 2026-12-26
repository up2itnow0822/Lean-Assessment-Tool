"""Resolve explicit function inputs where their types were written."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import Protocol

from .default_types import retained_types
from .domain_names import mentioned, parameter_group
from .identifiers import canonical, first_component
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters, Shape, Uses, Variable
from .specialization import optional_parts
from .syntax import LOCAL_BINDINGS, signature_tokens
from .type_terms import (
    ARROWS,
    Binding,
    arrow_domains,
    codomain,
    element_type,
    group_indices,
    lambda_arrow,
    local_binding,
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

    def standard_optional(self, name: str) -> bool: ...

    def role(self, domain: list[Token], local: Exports) -> bool | None: ...

    def binding(self, typ: list[Token], binders: Exports) -> Declaration: ...

    def binding_result(
        self, parts: Binding, binders: Exports | None, depth: int
    ) -> tuple[list[Token], Exports | None]: ...


def function_type(
    scope: InputScope, typ: list[Token], local: Exports
) -> tuple[list[Token], Exports]:
    """Read the body of type-level lets before splitting any arrows.

    The body may begin with a quantified binder. An arrow in the
    initializer, or after a quantifier, cannot stand in for that binder.
    """
    if not typ or typ[0].value not in LOCAL_BINDINGS | {"("}:
        return typ, local
    for depth in range(16):
        term = ungroup(typ)
        if not term or term[0].value not in LOCAL_BINDINGS:
            return term, local
        parts = local_binding(term)
        if not parts:
            break
        typ, inner = scope.binding_result(parts, local, depth)
        local = inner or {}
    return [], local


def input_domain(
    scope: InputScope, domain: list[Token], local: Exports
) -> tuple[list[Token], list[Token]]:
    """The first argument of optParam is the type, its default is a separate value."""
    if parts := optional_parts(domain):
        name, carrier, value = parts
        if name not in local and scope.standard_optional(name):
            return carrier, value
    return domain, []


def with_default(
    scope: InputScope, decl: Declaration, default: list[Token], local: Exports
) -> Declaration:
    """Bind references where a default was written, before the new name enters scope."""
    if not default or default[0].value == "by":
        return decl
    refs = domain_dependencies(scope, default, local)
    return replace(decl, initializer=refs) if refs.names else decl


def domain_dependencies(
    scope: InputScope, domain: list[Token], local: Exports, *, section: bool = True
) -> Uses:
    """Separate written references from values whose type may carry a default."""
    if len(domain) == 1 and domain[0].kind == "ident":
        refs = {first_component(canonical(domain[0].value))}
    else:
        refs = mentioned(domain) if domain else set()
    bound = []
    defaults = set()
    for name in sorted(refs):
        value = local.get(name)
        if value is None and section and (var := scope.section_variable(name)):
            value = var.declaration
        if value:
            bound.append(name)
            if value.initializer.names:
                defaults.add(name)
    retained = (
        retained_types(
            domain, defaults, lambda head: scope._head(head, local), bound=frozenset(bound)
        )
        if defaults
        else set()
    )
    return Uses(tuple(bound), tuple(sorted(retained)))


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


def _subtype_shape(scope: InputScope, local: Exports, carrier: list[Token]) -> Shape | None:
    shape = scope._head("_root_.Subtype", None).shape
    if shape and carrier and scope.role(carrier, local) is True:
        return replace(shape, fields=(("val", True), ("property", True)))
    return shape


def input_shape(scope: InputScope, typ: list[Token], local: Exports) -> Shape | None:
    """Use an element type only for the corresponding standard sequence."""
    if not 1 <= len(typ) <= 96:
        return None
    term = ungroup(typ)
    shape = _direct_shape(scope, term, local)
    if len(term) < 2:
        return shape
    spelling = canonical(term[0].value)
    name = spelling.removeprefix("_root_.")
    if name not in {"Array", "List", "Vector", "Option"}:
        return shape
    if scope._head(spelling, local) is not scope._head("_root_." + name, None):
        return shape
    item = element_type(term, "_root_." + name)
    inner = _direct_shape(scope, item, local)
    if not inner:
        return shape
    return replace(shape or Shape((), constructor=None), sequence=(name, inner))


def _direct_shape(scope: InputScope, typ: list[Token], local: Exports) -> Shape | None:
    """Retain the constructor of a direct data parameter, never its arrow result."""
    if not 1 <= len(typ) <= 96:
        return None
    term = ungroup(typ)
    if not term:
        return None
    if (carrier := written_carrier(term)) is not None:
        builtin = scope._head("_root_.Subtype", None)
        if term[0].value == "{" or scope._head(canonical(term[0].value), local) is builtin:
            return _subtype_shape(scope, local, carrier)
    if term[0].kind != "ident":
        return None
    shape = scope._head(canonical(term[0].value), local).shape
    if shape and len(term) > 1:
        for i in group_indices(term, matching_pairs(term), 1, len(term)):
            if term[i].kind == "symbol" and term[i].value not in {"(", "{"}:
                return None
    return shape


def local_inputs(
    scope: InputScope, fields: list[tuple[str, list[Token]]], outer: Exports
) -> tuple[Parameters, Exports]:
    """A parameter may change the sort of later inputs and the result."""
    local = dict(outer)
    return _resolve(scope, fields, local), local


def _resolve(
    scope: InputScope,
    fields: list[tuple[str, list[Token]]],
    local: Exports,
    assigned: list[Token] | None = None,
) -> Parameters:
    inputs = []
    previous = None
    value = Declaration(False)
    role = None
    shape = None
    deps = Uses()
    default: list[Token] = []
    for name, domain in fields:
        if domain is not previous:
            previous = domain
            typ, optional = input_domain(scope, domain, local)
            default = assigned or optional
            role = scope.role(typ, local)
            shape = input_shape(scope, typ, local) if role is False else None
            value = with_default(scope, scope.binding(typ, local), default, local)
            deps = domain_dependencies(scope, typ, local, section=False) if local else Uses()
        name = canonical(name)
        inputs.append(
            Parameter(
                name,
                role,
                defaulted=bool(default),
                domain=deps,
                initializer=value.initializer,
                shape=shape,
            )
        )
        if name and name != "_":
            local[name] = value
    return tuple(inputs)


Group = tuple[list[tuple[str, list[Token]]], bool]


def binder_fields(head: list[Token]) -> Iterator[Group]:
    for fields, implicit, _ in binder_layout(head):
        yield fields, implicit


def _assigned(group: list[Token]) -> list[Token]:
    if group[0].value == "(":
        for j, word in signature_tokens(group[1:-1], 0):
            if word == ":=":
                return group[j + 2 : -1]
    return []


def binder_layout(
    head: list[Token],
) -> Iterator[tuple[list[tuple[str, list[Token]]], bool, list[Token]]]:
    """Preserve defaults on explicit parameters without consuming type-local assignments."""
    pairs = matching_pairs(head)
    # Universe parameters such as f.{u,v} are not term arguments.
    levels = len(head) > 1 and head[0].value == "." and head[1].value == "{"
    i = pairs.get(1, len(head)) + 1 if levels else 0
    while i < len(head):
        word = head[i].value
        if i in pairs and word in {"(", "{", "⦃", "["}:
            end = pairs[i] + 1
            group = head[i:end]
            yield parameter_group(group), word != "(", _assigned(group)
            i = end
        elif head[i].kind == "ident":
            yield [(word, [])], False, []
            i += 1
        else:
            yield [], False, []
            return


def explicit_inputs(
    scope: InputScope, head: list[Token], outer: Exports
) -> tuple[Parameters, Exports] | None:
    """Carry written defaults through a local helper's typed binder groups."""
    if len(head) > 96:
        return None
    slots = []
    local = dict(outer)
    for fields, implicit, default in binder_layout(head):
        if implicit or not fields or not all(typ for _, typ in fields):
            return None
        slots.extend(_resolve(scope, fields, local, default))
    return tuple(slots), local


def _domains(
    typ: list[Token], scope: InputScope | None, local: Exports | None
) -> Iterator[list[Token]]:
    # Ordinary signatures need one linear pass. In a short dependent chain
    # an intervening let sees preceding binders, so consume one input at a
    # time and introduce its bindings only when we reach its continuation.
    if (
        scope is None
        or local is None
        or len(typ) > 96
        or not any(t.value in LOCAL_BINDINGS for t in typ)
    ):
        yield from arrow_domains(typ)
        return
    while typ:
        term, visible = function_type(scope, typ, local)
        if visible is not local:
            local.update(visible)
        parts = arrow_domains(term)
        if not parts:
            return
        yield parts[0]
        typ = term[len(parts[0]) + 1 :]


def _quantifier(domain: list[Token]) -> Iterator[Group]:
    if len(domain) > 1 and domain[1].kind == "ident" and (bare := list(typed_binders(domain))):
        yield bare, False
    else:
        yield from binder_fields(domain[1:])


def arrow_groups(
    typ: list[Token], scope: InputScope | None = None, local: Exports | None = None
) -> Iterator[Group]:
    if not any(t.value in ARROWS or t.value in {"∀", "forall"} for t in typ):
        return
    for domain in _domains(typ, scope, local):
        if domain[0].value in LOCAL_BINDINGS:
            yield [], False
            return
        if domain[0].value in {"∀", "forall"}:
            yield from _quantifier(domain)
            continue
        if (
            domain[0].value in {"(", "{", "⦃", "["}
            and matching_pairs(domain).get(0) == len(domain) - 1
            and (binders := list(typed_binders(domain)))
        ):
            yield binders, domain[0].value != "("
            continue
        yield [("_", domain)], False


def lambda_binders(head: list[Token]) -> list[tuple[str, list[Token]]]:
    """Keep the declared positions of direct lambda parameters, including wildcards."""
    result = []
    for fields, implicit in binder_fields(head):
        if implicit or not fields:
            return []
        result.extend(fields)
    return result


def domains(typ: list[Token], *, include_implicit: bool = False) -> list[tuple[str, list[Token]]]:
    """Implicit inputs only have a known position in an explicit @ application."""
    if len(typ) > 96:
        return []
    result = []
    for fields, implicit in arrow_groups(typ):
        if (implicit and not include_implicit) or not fields:
            return []
        result.extend(fields)
    return result


def named_inputs(scope: InputScope, typ: list[Token], local: Exports) -> Parameters:
    """Resolve a bare type alias under the binders visible at the use site."""
    if not typ or len(typ) > 96:
        return ()
    term = ungroup(typ)
    if len(term) != 1 or term[0].kind != "ident":
        return ()
    return scope._head(canonical(term[0].value), local).function_domain


def function_inputs(
    scope: InputScope, typ: list[Token], outer: Exports
) -> tuple[Parameters, Exports]:
    """Resolve a function value whose arguments must all be explicit."""
    if len(typ) > 96:
        return (), outer
    if alias := named_inputs(scope, typ, outer):
        return alias, outer
    local = dict(outer)
    slots = []
    for fields, implicit in arrow_groups(typ, scope, local):
        if implicit or not fields:
            return (), outer
        slots.extend(_resolve(scope, fields, local))
    return tuple(slots), local


def function_domain(scope: InputScope, term: list[Token]) -> Parameters:
    """Retain only an established data codomain and at least one known input role."""
    if alias := named_inputs(scope, term, {}):
        return alias
    if len(term) > 96 or not any(t.value in ARROWS or t.value in {"∀", "forall"} for t in term):
        return ()
    inputs, names = function_inputs(scope, term, {})
    if not any(p.proof is not None for p in inputs):
        return ()
    if scope.role(term, {}) is False:
        return inputs
    # The written codomain can itself name a function which returns data.
    target = codomain(term)
    if len(target) == 1 and scope._head(canonical(target[0]), names).function_domain:
        return inputs
    return ()


def result_bindings(scope: InputScope, typ: list[Token], outer: Exports | None) -> Exports | None:
    """Introduce typed universal binders before reading their final codomain.

    In ∀ p : Prop, p → p the final p denotes a proposition. The same
    spelling bound by ∀ p : Type instead supplies the program's result type.
    Inner groups of an earlier input do not introduce names in that result.
    """
    if len(typ) > 512 or not any(t.value == ":" for t in typ):
        return outer
    local = None
    for fields, _ in arrow_groups(typ):
        previous = None
        binding = Declaration(False)
        for name, domain in fields:
            if name == "_" or not domain:
                continue
            if local is None:
                local = dict(outer or {})
            if domain is not previous:
                binding = scope.binding(domain, local)
                previous = domain
            local[canonical(name)] = binding
    return local if local is not None else outer

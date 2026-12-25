"""Resolve explicit function inputs where their types were written."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import Protocol

from .domain_names import mentioned, parameter_group
from .identifiers import canonical, first_component
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters, Uses, Variable
from .specialization import optional_type
from .syntax import LOCAL_BINDINGS, signature_tokens
from .type_terms import (
    ARROWS,
    Binding,
    arrow_domains,
    local_binding,
    matching_pairs,
    typed_binders,
    ungroup,
)


class InputScope(Protocol):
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
    if not optional_type(domain):
        return domain, []
    body = ungroup(domain)
    name = canonical(body[0].value)
    if name in local or not scope.standard_optional(name):
        return domain, []
    close = matching_pairs(body).get(1, 1)
    return body[1 : close + 1], body[close + 1 :]


def with_default(
    scope: InputScope, decl: Declaration, default: list[Token], local: Exports
) -> Declaration:
    """Bind references where a default was written, before the new name enters scope."""
    if not default or default[0].value == "by":
        return decl
    refs = domain_dependencies(scope, default, local)
    return replace(decl, initializer=refs) if refs.names else decl


def _type_source(domain: list[Token]) -> str:
    """A comparison can infer its type from its first operand.

    In `k = k` the compiler may insert `@Eq (optParam Nat n) k k`.
    The n is absent from `@Eq Nat k k` or `Nat.lt k 5`.
    """
    body = ungroup(domain)
    if len(body) < 3:
        return ""
    if body[0].value.removeprefix("_root_.") in {"Eq", "Ne", "LT.lt", "LE.le", "GT.gt", "GE.ge"}:
        return canonical(body[1].value)
    if body[1].value in {"=", "≠", "<", ">", "≤", "≥", "<=", ">=", "==", "!=", "+", "-", "*"}:
        return canonical(body[0].value)
    return ""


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
    retained = defaults.intersection({_type_source(domain)}) if defaults else set()
    return Uses(tuple(bound), tuple(sorted(retained)))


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
    deps = Uses()
    default: list[Token] = []
    for name, domain in fields:
        if domain is not previous:
            previous = domain
            typ, optional = input_domain(scope, domain, local)
            default = assigned or optional
            role = scope.role(typ, local)
            value = with_default(scope, scope.binding(typ, local), default, local)
            deps = domain_dependencies(scope, typ, local, section=False) if local else Uses()
        name = canonical(name)
        inputs.append(
            Parameter(
                name, role, defaulted=bool(default), domain=deps, initializer=value.initializer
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


def function_inputs(
    scope: InputScope, typ: list[Token], outer: Exports
) -> tuple[Parameters, Exports]:
    """Resolve a function value whose arguments must all be explicit."""
    if len(typ) > 96:
        return (), outer
    local = dict(outer)
    slots = []
    for fields, implicit in arrow_groups(typ, scope, local):
        if implicit or not fields:
            return (), outer
        slots.extend(_resolve(scope, fields, local))
    return tuple(slots), local

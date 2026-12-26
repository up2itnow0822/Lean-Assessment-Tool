"""Find the owner of a method when the receiver itself is a proof."""

from __future__ import annotations

from collections.abc import Iterator

from .case_terms import alternatives
from .case_values import introductions, subject
from .identifiers import canonical, first_component, parent_name
from .model import Token
from .names import Declaration, Exports
from .prop_types import PropNames
from .records import Projection
from .signature_terms import annotated
from .type_ascriptions import ascribed_domain
from .type_terms import local_binding
from .value_scope import literal_receiver

_PENDING = Declaration(False, witness=True)


def _choice(props: PropNames, env: Exports, term: list[Token], depth: int) -> Declaration | None:
    # A missing branch can inherit the other branch's type. Conflicting
    # owners or an unknown expression must never select an arbitrary method.
    owner = None
    for arm in alternatives(term):
        inner = env | introductions(arm, props, env)
        item = _witness(props, inner, arm.result, depth + 1)
        if not item:
            return None
        if item is _PENDING:
            continue
        if owner and owner.receiver_type.removeprefix("_root_.") != item.receiver_type.removeprefix(
            "_root_."
        ):
            return None
        owner = item
    return owner


def _witness(
    props: PropNames, env: Exports, section: list[Token], depth: int
) -> Declaration | None:
    if depth >= 16:
        return None
    term, typ = annotated(section)
    if typ:
        decl = props.typed_value(typ, env)
        return decl if decl.witness else None
    if not term:
        return None
    if local := local_binding(term):
        name, header, domain, rhs, body = local
        if not name or header:
            return None
        value = props.typed_value(domain, env) if domain else _witness(props, env, rhs, depth + 1)
        return _witness(props, env | {name: value or Declaration(False)}, body, depth + 1)
    if term[0].value in {"if", "match"}:
        return _choice(props, env, term, depth)
    if term[0].value in {"sorry", "admit", "by"}:
        return _PENDING
    return _known(props, env, term)


def _known(props: PropNames, env: Exports, term: list[Token]) -> Declaration | None:
    if len(term) == 1:
        name = canonical(term[0].value)
        decl = props.core_witness(name, env) or props._head(name, env)
        if decl.witness and decl.receiver_type and (not decl.arity or decl.arity.accepts(0)):
            return decl
    decl = subject(props, env, term)
    if decl.receiver_type and (decl.witness or (decl.components and decl.components[0].inputs)):
        return decl
    return None


def _group_value(scope: PropNames, env: Exports, section: list[Token]) -> Declaration | None:
    if inner := scope._identity(section, env):
        return literal_receiver(scope, inner) or subject(scope, env, inner)
    # A complete call to a file-level function is as informative as a
    # local binding. A bare name has separate shadow and namespace rules.
    if len(section) > 1 or "." in section[0].value:
        value = subject(scope, env, section)
        if value.receiver_type and (not value.arity or value.arity.accepts(0)):
            return value
    if section[0].value.removeprefix("_root_.") in {"some", "Option.some"}:
        option = subject(scope, env, section)
        if option.receiver_type.removeprefix("_root_.") == "Option":
            return option
    return None


def grouped_owner(n: Projection, a: int, b: int) -> Declaration | None:
    if not 0 < b - a <= 96:
        return None
    section = n.tokens[a:b]
    if literal := literal_receiver(n.scope_at(a), section):
        return literal
    scope = n.scope_at(a)
    env = n.visible_types(section, a)
    # Keep the innermost grouping for a type ascription. Stripping it
    # turns the colon and the type into apparent extra arguments.
    if n.pairs.get(a - 1) == b and ascribed_domain(n.tokens[a - 1 : b + 1]):
        section = n.tokens[a - 1 : b + 1]
    if value := _group_value(scope, env, section):
        return value
    owner = _witness(scope, env, section, 0)
    return owner if owner and owner.receiver_type else None


def piped_owner(n: Projection, first: int, pipe: int) -> Declaration | None:
    """The operator supplies an entire call to a method on its result."""
    term = n.tokens[first:pipe]
    scope = n.scope_at(first)
    if not term or scope.notation.defines("|"):
        return None
    value = subject(scope, n.visible_types(term, first), term)
    if not value.receiver_type or value.witness or (value.arity and not value.arity.accepts(0)):
        return None
    return value


def _settled(value: Declaration | None) -> bool:
    """Some calls still carry their original parameters in an expression.

    The local initializer can establish that all of them have been filled.
    """
    return bool(value and value.receiver_type and (not value.arity or value.arity.accepts(0)))


def inferred_member(n: Projection, i: int, name: str) -> tuple[str, Declaration] | None:
    t = n.tokens[i]
    props = n.scope_at(i)
    if (binder := n.local_binder(t)) is not None:
        key = first_component(name)
        # A match arm can bind a projected value without an assignment.
        # Prefer the type captured at this use inside the arm.
        owner = n.receiver_bindings.get(t.start)
        if not _settled(owner):
            if binder not in n.local_types.elements and n.tokens[binder + 1].value != ":=":
                return None
            owner = n.visible_types([t], i).get(key)
        if owner and _settled(owner):
            return name[len(key) + 1 :], owner
        return None
    key = parent_name(name)
    if key and not props._find(name, None) and (owner := props.core_witness(key, n.binders)):
        return name[len(key) + 1 :], owner
    return None


def _placeholder_method(n: Projection, i: int) -> str:
    """Only the member following a section placeholder can be a program link."""
    if i + 2 < len(n.tokens) and n.tokens[i + 1].value == ".":
        member = n.tokens[i + 2]
        if member.kind == "ident" and n.tokens[i + 1].end == member.start:
            return canonical(member.value)
    return ""


def inferred_members(n: Projection, start: int) -> Iterator[tuple[int, int, str, Declaration]]:
    """Include a bare constructor and a method on an inferred local alias."""
    for i in range(start, len(n.tokens)):
        t = n.tokens[i]
        if t.value == "·" and i in n.local_types.elements:
            if label := _placeholder_method(n, i):
                yield i, i + 2, label, n.local_types.elements[i]
            continue
        if t.kind != "ident" or "." not in t.value:
            continue
        name = canonical(t.value)
        if first_component(name) == name or not n.scope_at(i).may_have_inputs(name):
            continue
        if found := inferred_member(n, i, name):
            label, owner = found
            yield i, i, label, owner

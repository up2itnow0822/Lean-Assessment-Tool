"""Inspect structure fields from left to right, including their local types and defaults."""

from __future__ import annotations

from collections.abc import Collection, Iterator
from dataclasses import dataclass, replace
from typing import Protocol

from .call_groups import ArgumentTarget, ElementBindings
from .constructor_types import field_type
from .domain_names import TypeScopes
from .identifiers import KEYWORDS, canonical, first_component
from .input_roles import (
    Group,
    arrow_groups,
    binder_fields,
    function_inputs,
    lambda_binders,
    local_inputs,
)
from .lexer import CLOSE
from .model import Token
from .names import Arity, Declaration, Exports, FieldType, PatternFields, Record, Shape
from .parent_fields import Parent, bindings, extended_shape, member_domain, parent_fields
from .prop_types import PropNames
from .specialization import arity
from .syntax import Command, Scope, outer_indices, signature_tokens
from .type_terms import is_predicate_type, matching_pairs, typed_binders


class Projection(ArgumentTarget, Protocol):
    tokens: list[Token]
    parameters_start: int
    parameters_end: int
    default_ends: dict[int, int]
    pairs: dict[int, int]
    body: int
    result_end: int
    props: PropNames
    binders: Exports
    receiver_bindings: dict[int, Declaration]
    expression_scopes: dict[int, PropNames]
    open_labels: set[int]
    open_terms: set[int]

    @property
    def local_types(self) -> ElementBindings: ...
    @property
    def type_scopes(self) -> TypeScopes: ...
    @property
    def initializer_limits(self) -> dict[int, int]: ...
    def scope_at(self, index: int) -> PropNames: ...
    def helper_arguments(self, separator: int) -> Exports: ...
    def helper_parameter(self, token: Token) -> Declaration | None: ...
    def local_binder(self, token: Token) -> int | None: ...
    def visible_types(self, term: list[Token], before: int) -> Exports: ...
    def proof_term(self, first: int, end: int) -> bool: ...
    def hide(self, a: int, b: int) -> None: ...


def _assigned_field(t: list[Token], start: int, end: int) -> bool:
    """Check just this entry. A later assignment cannot turn `; simp` into a field."""
    for i in outer_indices(t, start + 1):
        if i >= end:
            break
        if t[i].line > t[i - 1].line and t[i].layout_column <= t[start].layout_column:
            break
        if t[i].value in {":=", "|"}:
            return True
        if t[i].kind != "ident" and t[i].value not in {"(", ")", "{", "}", "[", "]", "⦃", "⦄", "_"}:
            return False
    return False


def _starts_field(
    t: list[Token], start: int, end: int, names: Collection[str], partial: bool
) -> bool:
    """Only break a tactic or quantified term at a plausible initializer."""
    if start >= end:
        return True
    known = first_component(canonical(t[start].value)) in names
    # A tactic like `have saved := n` or `let saved := n` also contains
    # an assignment. Quoted field names remain distinct from keywords.
    if t[start].value in KEYWORDS or (not known and not partial):
        return False
    if start + 1 == end or t[start + 1].value in {",", ";", ":"}:
        return known
    return _assigned_field(t, start, end)


def entries(
    t: list[Token],
    start: int,
    end: int,
    separator: str = "",
    names: Collection[str] = (),
    *,
    partial: bool = False,
) -> Iterator[tuple[int, int]]:
    """Declarations use indentation. Braces allow commas and where allows semicolons."""
    if start >= end:
        return
    base = t[start].layout_column
    first = start
    for i in outer_indices(t, start):
        if i >= end:
            break
        if t[i].value == separator and _starts_field(t, i + 1, end, names, partial):
            if first < i:
                yield first, i
            first = i + 1
        elif (
            i > first
            and t[i].line > t[i - 1].line
            and t[i].layout_column == base
            and t[i].value not in CLOSE
        ):
            yield first, i
            first = i
    if first < end:
        yield first, end


@dataclass(slots=True)
class Member:
    name: str
    declaration: Declaration
    role: bool | None
    value: int
    owner: FieldType

    @property
    def proof(self) -> bool:
        return self.role is True


def _constructor(t: list[Token], start: int) -> tuple[str, int]:
    """Strip the optional constructor header before measuring field indentation."""
    first = start
    if first < len(t) and t[first].value in {"private", "protected", "public"}:
        first += 1
    if first + 1 < len(t) and t[first + 1].value == "::":
        return canonical(t[first].value), first + 2
    return "mk", start


def _field_type(
    header: list[Token], typ: list[Token], params: Exports, props: PropNames
) -> tuple[Declaration, bool | None]:
    """A field can take arguments after the projection has supplied the record."""
    local = props.binders(header, params)
    decl = props.binding(typ, local, header)
    if decl.predicate and header:
        decl = replace(decl, arity=arity(header, []).followed_by(decl.arity or Arity(0, 0)))
    fields = lambda_binders(header)
    if fields or not header:
        first, _ = local_inputs(props, fields, params)
        rest, _ = function_inputs(props, typ, local)
        if first or rest:
            decl = replace(decl, field_inputs=first + rest)
    return decl, props.role(typ, local)


def _result_layout(
    header: list[Token], typ: list[Token], params: Exports, props: PropNames
) -> FieldType:
    """A parameter written before the colon adds an arrow to the field type."""
    if not header:
        return field_type(props, typ, params)
    binders = lambda_binders(header)
    if not binders or len(binders) > 16:
        return ""
    target = field_type(props, typ, props.binders(header, params))
    if not target:
        return ""
    for _ in binders:
        target = Shape((), constructor=None, callback=target)
    return target


def _member(t: list[Token], params: Exports, props: PropNames) -> Member | None:
    if len(t) < 3 or t[0].kind != "ident":
        return None
    colon, end = None, len(t)
    for i, word in signature_tokens(t, 1):
        if word == ":" and colon is None:
            colon = i
        elif word == ":=":
            end = i
            break
    if colon is None or colon + 1 >= end:
        return None
    typ = t[colon + 1 : end]
    decl, role = _field_type(t[1:colon], typ, params, props)
    # Keep nominal types instead of recursively copying entire record layouts.
    owner = _result_layout(t[1:colon], typ, params, props) if not role else ""
    return Member(canonical(t[0].value), decl, False if owner else role, end + 1, owner)


def _bounds(t: list[Token], a: int, b: int) -> tuple[int, int]:
    """A named instance or implicit field still contributes to a class's universe."""
    if t[a].value in {"[", "{", "⦃"} and matching_pairs(t[a:b]).get(0) == b - a - 1:
        return a + 1, b - 1
    return a, b


def _projection(decl: Declaration, is_class: bool) -> Declaration:
    """Record projections take the receiver explicitly. Classes infer the instance."""
    if not decl.predicate or is_class:
        return decl
    explicit = Arity(1, 1).followed_by(decl.arity or Arity(0, 0))
    return replace(decl, arity=explicit)


def _fields(
    cmd: Command,
    start: int,
    params: Exports,
    props: PropNames,
    name: str,
    record: Record,
) -> list[Member] | None:
    """Only a complete sequence determines a constructor's argument positions."""
    t = cmd.tokens
    fields = []
    complete = True
    for index, (a, b) in enumerate(entries(t, start, len(t))):
        if index >= 256:
            return None
        start_token, stop_token = _bounds(t, a, b)
        member = _member(t[start_token:stop_token], params, props)
        if member is None:
            complete = False
            continue
        record.labels.add(start_token)
        if start_token != a:
            record.implicit_fields = True
        record.field_starts[member.name] = b
        record.field_types[start_token] = start_token + member.value - 1
        params[member.name] = member.declaration
        record.projections[name + "." + member.name] = _projection(
            member.declaration, cmd.kind == "class"
        )
        fields.append(member)
        if start_token + member.value < stop_token:
            record.defaults.append((start_token + member.value, stop_token, member.proof))
    return fields if complete else None


def _parent_is_proof(parent: list[Token], params: Exports, props: PropNames) -> bool:
    # An explicitly named parent is written «projection : Parent α».
    if len(parent) > 2 and parent[1].value == ":":
        parent = parent[2:]
    if any(parent[i].value == ":" for i in outer_indices(parent)):
        return False
    return props.proposition(parent, params)


def _inheritance(header: list[Token], params: Exports, props: PropNames) -> bool | None:
    """None means no inheritance. A single data-bearing parent disqualifies inference."""
    if not any(t.value == "extends" for t in header):
        return None
    start = None
    end = len(header) - int(header[-1].value in {"where", ":="})
    for i in outer_indices(header):
        if start is None:
            if header[i].value == ":":
                return False
            if header[i].value == "extends":
                start = i + 1
        elif header[i].value == ",":
            if not _parent_is_proof(header[start:i], params, props):
                return False
            start = i + 1
    return None if start is None else _parent_is_proof(header[start:end], params, props)


def _set_shape(
    record: Record, name: str, members: list[Member], header: list[Token], constructor: str
) -> None:
    """Numeric projections are reliable for a complete, unextended record."""
    fields = tuple((m.name, m.role) for m in members)
    for i, (label, _) in enumerate(fields, 1):
        record.projections[f"{name}.{i}"] = record.projections[name + "." + label]
    if not any(v.value in {"{", "⦃", "["} for v in header):
        names = tuple(canonical(k) for k, _ in typed_binders(header))
        owners = tuple(m.owner for m in members)
        record.shape = Shape(fields, names, constructor, owners if any(owners) else ())


def _constructor_value(record: Record, name: str, first: Token, proof: bool) -> None:
    """The result of a complete record constructor application can receive methods."""
    shape = record.shape
    if not shape or not shape.constructor or first.value in {"private", "protected"}:
        return
    count = len(shape.fields)
    witness = proof or record.inferred
    record.projections[name + "." + shape.constructor] = Declaration(
        False,
        arity=Arity(count, count),
        witness=witness,
        receiver_type="" if witness else "_root_." + name,
    )


def _layout(
    record: Record,
    members: list[Member],
    parents: list[Parent | None],
    header: list[Token],
    name: str,
    constructor: str,
) -> None:
    if members and not parents and not record.implicit_fields:
        _set_shape(record, name, members, header, constructor)
    if record.shape is None:
        slots = [(m.name, m.role, m.owner) for m in members]
        record.shape = extended_shape(
            parents,
            slots,
            header,
            constructor,
            header[0].value == "structure" and not record.implicit_fields,
        )


def _describe(cmd: Command, typ: list[Token], body: int, props: PropNames, name: str) -> Record:
    record = Record()
    if cmd.kind not in {"structure", "class"} or cmd.rest[0].value == "inductive":
        return record
    header = cmd.tokens[cmd.head : body]
    params = props.binders(header)
    inherited = _inheritance(header, params, props)
    parents = parent_fields(header, params, props)
    constructor, start = _constructor(cmd.tokens, body)
    record.inherited = bindings(parents)
    params.update(record.inherited)
    record.field_starts.update(dict.fromkeys(record.inherited, start))
    fields = _fields(cmd, start, params, props, name, record)
    if fields is None:
        return record
    eligible = bool(fields) and not typ if inherited is None else inherited
    record.inferred = eligible and all(m.proof for m in fields)
    _layout(record, fields, parents, header, name, constructor)
    if record.shape and body < len(cmd.tokens):
        domains = dict(record.inherited)
        domains.update((m.name, member_domain(m.declaration)) for m in fields)
        record.shape = replace(record.shape, domains=tuple(domains.items()))
        _constructor_value(record, name, cmd.tokens[body], is_predicate_type(typ))
    return record


def _field_owner(domain: list[Token], scope: PropNames, local: Exports, current: str) -> str:
    if not domain or not all(t.kind == "ident" for t in domain):
        return ""
    name = canonical(domain[0].value)
    if name in local:
        return ""
    # While the type is being registered it cannot yet be looked up by name.
    if name in {current, current.rpartition(".")[2]}:
        return "_root_." + current
    return scope.nominal(name)


def _constructor_inputs(t: list[Token], at: int) -> Iterator[Group]:
    """Accept both `| box (n : Nat)` and `| box : Nat → Box`."""
    terms = t[at : at + 97]
    split = None
    end = len(terms)
    for j in outer_indices(terms):
        word = terms[j].value
        if word in {"|", "deriving"}:
            end = j
            break
        if word == ":" and split is None:
            split = j
    if end > 96:
        return
    yield from binder_fields(terms[: end if split is None else split])
    if split is not None:
        yield from arrow_groups(terms[split + 1 : end])


def _pattern_fields(
    t: list[Token], at: int, scope: PropNames, params: Exports, current: str
) -> PatternFields:
    """Use only explicit, typed fields. Resolve names where they were declared."""
    if at >= len(t) or t[at].value not in {"(", "{", "⦃", "[", ":"}:
        return ()
    local = dict(params)
    result = []
    for group, implicit in _constructor_inputs(t, at):
        if not group or not group[0][1]:
            break
        domain = group[0][1]
        owner = _field_owner(domain, scope, local, current)
        inputs, _ = function_inputs(scope, domain, local)
        for key, _ in group:
            if not implicit:
                result.append((canonical(key), owner, inputs))
            local[canonical(key)] = Declaration(False)
    return tuple(result)


def _constructors(
    cmd: Command, start: int, name: str, record: Record, proof: bool, props: PropNames
) -> None:
    """Constructor names introduce labels. Only constructors of a Prop are witnesses."""
    header = cmd.tokens[cmd.head : start]
    params = None if proof or len(header) > 96 else props.binders(header)
    for i in outer_indices(cmd.tokens, start):
        if cmd.tokens[i].value != "|" or i + 1 >= len(cmd.tokens):
            continue
        pos = i + 1
        private = cmd.tokens[pos].value in {"private", "protected"}
        pos += int(private)
        if pos >= len(cmd.tokens) or cmd.tokens[pos].kind != "ident":
            continue
        record.labels.add(pos)
        record.constructors.append(pos)
        if private:
            continue
        token = cmd.tokens[pos]
        if len(name) + len(token.value) > 2048:
            raise ValueError("Qualified constructor name exceeds 2,048 characters")
        fields = () if params is None else _pattern_fields(cmd.tokens, pos + 1, props, params, name)
        record.projections[name + "." + canonical(token.value)] = Declaration(
            False, witness=proof, pattern_fields=fields
        )


def describe_record(
    cmd: Command, scope: Scope, typ: list[Token], body: int, props: PropNames
) -> Record:
    """Remember both a record's constructor details and the types of its projections."""
    if not cmd.local_name():
        return Record()
    name = canonical(scope.name(cmd))
    record = _describe(cmd, typ, body, props, name)
    if cmd.kind in {"inductive", "coinductive"} or (
        cmd.kind == "class" and cmd.rest[0].value == "inductive"
    ):
        proof = cmd.kind == "inductive" and is_predicate_type(typ)
        _constructors(cmd, body, name, record, proof, props)
    return record

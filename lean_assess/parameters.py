"""Read supported call signatures without reducing types or loading a project."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field, replace
from itertools import pairwise
from typing import Protocol

from .domain_names import Earlier, default_names, mentioned
from .identifiers import canonical, parent_name
from .input_roles import (
    Group,
    InputScope,
    arrow_groups,
    binder_fields,
    binder_layout,
    domain_dependencies,
    function_inputs,
    input_domain,
    with_default,
)
from .model import Token
from .names import Arity, Declaration, Exports, Parameter, Parameters, Record, Variable
from .section_vars import SectionSlots
from .specialization import arity
from .syntax import NAMED_PROGRAMS, QUANTIFIERS, TYPES, Command, signature_tokens
from .type_terms import ARROWS, arrow_domains, matching_pairs, typed_binders, ungroup


class ParameterScope(InputScope, Protocol):
    """The visible signatures needed while reading a list of binders."""

    variables: dict[str, list[Variable]]
    section_slots: SectionSlots

    def nominal(self, name: str) -> str: ...

    def auto_type(self, name: str) -> bool: ...

    def requirements(self, label: str) -> tuple[tuple[str, int], ...]: ...

    def infer_proposition(self, domain: list[Token], local: Exports) -> None: ...


def binder_groups(head: list[Token]) -> list[Earlier]:
    """Keep untyped binders and instance constraints in their written order."""
    groups = []
    for fields, _ in binder_fields(head):
        if fields:
            names = [canonical(name) for name, _ in fields if name != "_"]
            groups.append(Earlier(names, fields[0][1]))
    return groups


def complete_binders(
    props: ParameterScope, head: list[Token], local: Exports, *, shadow: bool = False
) -> None:
    """Supply names and simple constraints omitted from ordinary typed binders."""
    for group, _ in binder_fields(head):
        if not group:
            continue
        domain = group[0][1]
        if domain:
            props.infer_proposition(domain, local)
            continue
        for name, _ in group:
            key = canonical(name)
            if key != "_" and (shadow or key not in local):
                local[key] = Declaration(False)


def _receiver_type(typ: list[Token], owner: str, scope: ParameterScope) -> bool:
    """Dot notation inserts the receiver at its first matching explicit type."""
    if not owner or not typ:
        return False
    field = ungroup(typ)
    if not field or arrow_domains(field):
        return False
    return scope.nominal(canonical(field[0].value)).removeprefix("_root_.") == owner


def _instance_starts(head: list[Token]) -> set[int]:
    """The final pair of names in a simple [Class α] or [inst : Class α] binder."""
    return {
        head[j - 2].start
        for i, j in matching_pairs(head).items()
        if head[i].value == "[" and j - i >= 3
    }


def class_slots(head: list[Token]) -> tuple[tuple[str, int], ...]:
    """For structure Table (α β : Type) [BEq β], record the second type argument."""
    if len(head) > 192 or not any(t.value == "[" for t in head):
        return ()
    positions: dict[str, int] = {}
    required = []
    brackets = _instance_starts(head)
    for fields, implicit in binder_fields(head):
        if not fields:
            break
        if not implicit:
            for key, _ in fields:
                positions[canonical(key)] = len(positions)
            continue
        domain = fields[0][1]
        if len(domain) == 2 and domain[0].start in brackets:
            key = canonical(domain[1].value)
            if key in positions:
                required.append((domain[0].value.removeprefix("_root_."), positions[key]))
    return tuple(required)


def _type_inputs(decl: Declaration, fields: list[Token]) -> Declaration:
    # A project scan of Init includes the class declaration itself.
    # A different, nearer class can take data rather than a proposition.
    takes_prop = (
        len(fields) >= 5
        and fields[0].value == "("
        and fields[1].kind == "ident"
        and [t.value for t in fields[2:5]] == [":", "Prop", ")"]
    )
    return replace(decl, class_slots=class_slots(fields), proposition_input=takes_prop)


def declared_inputs(
    decl: Declaration, cmd: Command, header: list[Token], typ: list[Token], slots: Parameters
) -> Declaration:
    """Keep the arity of a direct alias when it introduces no inputs of its own."""
    if cmd.kind not in NAMED_PROGRAMS:
        return decl
    if cmd.kind in TYPES:
        decl = _type_inputs(decl, header[cmd.parameters_start :])
    inputs = arity(header[cmd.parameters_start :], typ)
    # Generalized section inputs precede written inputs, including optional ones.
    extra = sum(p.generalized and not p.implicit for p in slots)
    if extra:
        inputs = Arity(extra, extra).followed_by(inputs)
    if decl.arity is not None:
        inputs = inputs.followed_by(decl.arity)
    elif not (typ or decl.predicate or inputs.total or cmd.kind in TYPES):
        return decl
    return replace(decl, arity=inputs)


def _class_uses(props: ParameterScope, typ: list[Token]) -> Iterator[tuple[str, str]]:
    """Match visible type arguments to declared instance requirements."""
    if not props.section_slots.instances:
        return
    for i, token in enumerate(typ):
        if token.kind != "ident" or i and typ[i - 1].value == "@":
            continue
        for label, index in props.requirements(token.value):
            j = i + 1 + index
            if j < len(typ) and all(t.kind == "ident" for t in typ[i + 1 : j + 1]):
                yield label, canonical(typ[j].value)


def _visibility(props: ParameterScope, key: str, depth: int, implicit: bool) -> None:
    """The command 'variable {α}' changes binder visibility in this scope."""
    if prior := props.section_variable(key):
        binding = prior._replace(depth=depth, implicit=implicit)
        props.section_slots.push(props.variables, key, binding)


def _generalize(props: ParameterScope, domain: list[Token], depth: int) -> None:
    """'variable [Monad m]' also introduces the otherwise unbound m."""
    if len(domain) > 192:
        return
    for key in _letters(domain):
        if key not in props.variables and props.auto_type(key):
            var = Variable(depth, Declaration(False), True, None, (), domain[0].start, True)
            props.section_slots.push(props.variables, key, var)


def _variable_declaration(
    props: ParameterScope, domain: list[Token], local: Exports
) -> Declaration:
    """Retain the parameter roles of a function passed as a section variable."""
    decl = props.binding(domain, local)
    inputs, _ = function_inputs(props, domain, local)
    return replace(decl, inputs=inputs) if inputs else decl


def _section_input(
    props: ParameterScope,
    local: Exports,
    domain: list[Token],
    assigned: list[Token],
    implicit: bool,
    depth: int,
) -> Variable:
    """Keep names in the variable's type distinct from those in its default."""
    _generalize(props, domain, depth)
    typ, optional = input_domain(props, domain, local)
    decl = _variable_declaration(props, typ, local)
    default = assigned or optional
    decl = with_default(props, decl, default, local)
    used = domain_dependencies(props, typ, local)
    deps = tuple(k for k in used.union(decl.default_references) if props.section_variable(k))
    return Variable(
        depth,
        decl,
        implicit,
        props.role(typ, local),
        deps,
        domain[0].start,
        defaulted=bool(default),
        depends_on=tuple(sorted(used.intersection(deps))),
    )


def register_variables(props: ParameterScope, tokens: list[Token], depth: int) -> None:
    """Record dependencies on earlier variables, shared by a whole binder group."""
    local: Exports = {}
    for fields, implicit, assigned in binder_layout(tokens):
        if not fields:
            continue
        if not fields[0][1]:
            for label, _ in fields:
                _visibility(props, canonical(label), depth, implicit)
            continue
        domain = fields[0][1]
        item = _section_input(props, local, domain, assigned, implicit, depth)
        for label, _ in fields:
            key = canonical(label)
            if key == "_" and implicit:
                props.section_slots.anonymous(depth, domain, item.dependencies)
            elif key != "_":
                props.section_slots.push(props.variables, key, item)
                local[key] = item.declaration


def _dependencies(
    props: ParameterScope, names: set[str], body: list[Token], required: set[tuple[str, str]]
) -> list[Parameter] | None:
    used = {key for key in names if props.section_variable(key)}
    if not used:
        return []
    if len(props.variables) > 192:
        return None
    pending = list(used)
    while pending:
        current = props.variables[pending.pop()][-1]
        for dep in current.dependencies:
            if dep not in used and props.section_variable(dep):
                used.add(dep)
                pending.append(dep)
    return props.section_slots.ordered(props.variables, used, body, required)


def _section(
    props: ParameterScope,
    groups: tuple[Group, ...],
    typ: list[Token],
    body: list[Token],
    captured: set[str],
    head: list[Token],
) -> list[Parameter] | None:
    """A binder can shadow a section variable after its own type is read."""
    if not props.variables:
        return []
    bound: set[str] = set()
    used = default_names(head)
    required = set(_class_uses(props, typ))
    for fields, _ in groups:
        if fields:
            used.update(mentioned(fields[0][1]) - bound)
            required.update(_class_uses(props, fields[0][1]))
            bound.update(canonical(name) for name, _ in fields)
    used.update(mentioned(typ) - bound)
    used.update(captured - bound)
    return _dependencies(props, used, body, required)


def _member_names(tokens: list[Token], bound: set[str]) -> set[str]:
    """Only member domains and results contribute to the enclosing type's inputs."""
    end = next((i for i, word in signature_tokens(tokens, 0) if word == ":="), len(tokens))
    colon = next((i for i, word in signature_tokens(tokens, 0) if word == ":"), end)
    local = bound.copy()
    used = set()
    for fields, _ in binder_fields(tokens[: min(colon, end)]):
        if fields:
            used.update(mentioned(fields[0][1]) - local)
            local.update(canonical(name) for name, _ in fields)
    return used | (mentioned(tokens[colon + 1 : end]) - local)


def type_section(
    props: ParameterScope, cmd: Command, head: list[Token], typ: list[Token], record: Record
) -> Parameters:
    """Generalize section variables in predicate types, even when the body is excluded."""
    if not props.variables or len(head) + len(typ) > 192 or len(record.labels) > 256:
        return ()
    labels = sorted(record.labels)
    captured: set[str] = set()
    bound: set[str] = set()
    for start, stop in pairwise([*labels, len(cmd.tokens)]):
        captured.update(_member_names(cmd.tokens[start + 1 : stop], bound))
        if cmd.kind in {"structure", "class"}:
            bound.add(canonical(cmd.tokens[start].value))
    inherited = _section(props, tuple(binder_fields(head)), typ, [], captured, head)
    return tuple(inherited or ())


def _quantified(typ: list[Token]) -> tuple[set[str], list[Token]]:
    """In ∀ y : Nat, x < y + bound, the variable y is already bound."""
    if not typ or typ[0].value not in QUANTIFIERS:
        return set(), typ
    end = next((i for i, t in enumerate(typ) if t.value in {":", ","}), 0)
    if end <= 1 or any(t.kind != "ident" for t in typ[1:end]):
        return set(), []
    return {t.value for t in typ[1:end]}, typ[end + 1 :]


def _dependent(typ: list[Token], pairs: dict[int, int]) -> Iterator[str]:
    """A dependent pair (a : α) × β a binds its own a."""
    for i, close in pairs.items():
        if close + 1 < len(typ) and typ[close + 1].value in ARROWS | {"×", "×'"}:
            yield from (name for name, _ in typed_binders(typ[i : close + 1]))


def _applied(typ: list[Token], i: int) -> bool:
    """An unknown function applied to another term is not an unbound letter."""
    if i and typ[i - 1].value == "~" and typ[i - 1].end == typ[i].start:
        return True
    if i and typ[i - 1].value not in ARROWS | {"(", "×", "×'", ",", "=", "≠", "∈", "⊕"}:
        return False
    if i + 1 == len(typ):
        return False
    arg = typ[i + 1]
    return arg.kind in {"ident", "number"} or arg.value == "("


def _letters(typ: list[Token]) -> Iterator[str]:
    """Find possible free names in a type, including Fin n and x < n."""
    bound, typ = _quantified(typ)
    if any(t.value in QUANTIFIERS or t.value in {"fun", "λ", "let", "by", "{"} for t in typ):
        return
    # Universe expressions in Type (max u v) do not add term arguments.
    pairs = matching_pairs(typ)
    bound.update(_dependent(typ, pairs))
    skip = 0
    for i, token in enumerate(typ):
        if i < skip:
            continue
        if i and typ[i - 1].value in {".", "Type", "Sort"}:
            skip = pairs.get(i, i) + 1
        elif token.kind == "ident" and token.value not in bound and not _applied(typ, i):
            yield token.value


@dataclass
class _Binders:
    scope: ParameterScope
    owner: str
    inputs: list[Parameter]
    local: Exports = field(default_factory=dict)
    inferred: dict[str, Parameter] = field(default_factory=dict)

    def infer(self, typ: list[Token]) -> None:
        for key in _letters(typ):
            if key in self.local or self.scope.section_variable(key) or key in self.inferred:
                continue
            if self.scope.auto_type(key):
                self.inferred[key] = Parameter(key, None, implicit=True, generalized=True)

    def dependencies(self, domain: list[Token]) -> tuple[str, ...]:
        if not self.local and not self.scope.variables:
            return ()
        refs = domain_dependencies(self.scope, domain, self.local)
        return tuple(sorted(k for k in refs if k in self.local or self.scope.section_variable(k)))

    def extend(self, typ: list[Token]) -> None:
        for fields, implicit in arrow_groups(typ, self.scope, self.local):
            if not fields:
                break
            self.add(fields, implicit)

    def add(
        self,
        fields: list[tuple[str, list[Token]]],
        implicit: bool,
        assigned: list[Token] | None = None,
    ) -> None:
        domain = fields[0][1]
        if len(domain) >= 3 and domain[0].value == "@" and domain[1].value == "&":
            domain = domain[2:]
        domain, optional = input_domain(self.scope, domain, self.local)
        self.infer(domain)
        self.scope.infer_proposition(domain, self.local)
        proof = self.scope.role(domain, self.local)
        receiver = not implicit and _receiver_type(domain, self.owner, self.scope)
        decl = self.scope.binding(domain, self.local) if domain else Declaration(False)
        default = assigned or optional
        decl = with_default(self.scope, decl, default, self.local)
        deps = self.dependencies(domain)
        for label, _ in fields:
            label = canonical(label)
            self.inputs.append(
                Parameter(
                    label, proof, implicit, receiver, defaulted=bool(default), depends_on=deps
                )
            )
            if receiver:
                receiver, self.owner = False, ""
            if label != "_":
                self.local[label] = decl


def parameters(
    props: ParameterScope,
    name: str,
    head: list[Token],
    typ: list[Token],
    body: list[Token],
    captured: set[str],
) -> Parameters:
    """Keep only positions whose order follows from the written declaration."""
    if len(head) + len(typ) > 192:
        return ()
    if head and head[-1].value in {":=", "|", "where"}:
        head = head[:-1]
    # A name in the result type belongs to that type. Only parameters
    # before the colon also bind references in the implementation.
    layout = list(binder_layout(head))
    written = tuple((fields, implicit) for fields, implicit, _ in layout)
    section = _section(props, written, typ, body, captured, head)
    if section is None:
        return ()
    binders = _Binders(props, parent_name(name), [])
    for fields, implicit, default in layout:
        if not fields:
            break
        binders.add(fields, implicit, default)
    else:
        binders.extend(typ)
    if not any(p.proof is not None for p in (*section, *binders.inputs)):
        return ()
    binders.infer(typ)
    return *section, *binders.inferred.values(), *binders.inputs

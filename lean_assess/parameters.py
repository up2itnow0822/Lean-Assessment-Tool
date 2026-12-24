"""Read supported call signatures without reducing types or loading a project."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Protocol

from .identifiers import canonical, first_component, parent_name
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters, Variable
from .type_terms import ARROWS, arrow_domains, matching_pairs, typed_binders, ungroup


class ParameterScope(Protocol):
    """The visible signatures needed while reading a list of binders."""

    variables: dict[str, list[Variable]]

    def nominal(self, name: str) -> str: ...

    def auto_type(self, name: str) -> bool: ...

    def role(self, domain: list[Token], local: Exports) -> bool | None: ...

    def binding(self, typ: list[Token], binders: Exports) -> Declaration: ...


def _standard() -> Exports:
    """Argument roles from tools/InputOracle.lean, recorded at package build time."""
    result = {}
    for row in Path(__file__).with_name("std-inputs.txt").read_text(encoding="utf-8").splitlines():
        name, visibility, roles, *labels = row.split()
        if roles == "->":
            result[name] = Declaration(
                False, protected=visibility == "protected", receiver_type=labels[0]
            )
            continue
        inputs = tuple(
            Parameter(label, role.upper() == "P", role.islower(), role == "R")
            for label, role in zip(labels, roles, strict=True)
        )
        result[name] = Declaration(False, protected=visibility == "protected", inputs=inputs)
    return result


STANDARD_INPUTS = _standard()


def _group(tokens: list[Token]) -> list[tuple[str, list[Token]]]:
    fields = list(typed_binders(tokens))
    if fields:
        return fields
    if len(tokens) > 4 and tokens[1].kind == "ident" and tokens[2].value == ":=":
        return [(tokens[1].value, [])]
    if tokens[0].value == "[":
        return [("_", [])]
    if all(t.kind == "ident" for t in tokens[1:-1]):
        return [(t.value, []) for t in tokens[1:-1]]
    return []


def _groups(head: list[Token]) -> Iterator[tuple[list[tuple[str, list[Token]]], bool]]:
    pairs = matching_pairs(head)
    # Universe parameters such as f.{u,v} are not term arguments.
    levels = len(head) > 1 and head[0].value == "." and head[1].value == "{"
    i = pairs.get(1, len(head)) + 1 if levels else 0
    while i < len(head):
        word = head[i].value
        if i in pairs and word in {"(", "{", "⦃", "["}:
            end = pairs[i] + 1
            yield _group(head[i:end]), word != "("
            i = end
        elif head[i].kind == "ident":
            yield [(word, [])], False
            i += 1
        else:
            yield [], False
            return


def _arrows(typ: list[Token]) -> Iterator[tuple[list[tuple[str, list[Token]]], bool]]:
    if not any(t.value in ARROWS or t.value in {"∀", "forall"} for t in typ):
        return
    for domain in arrow_domains(typ):
        if domain[0].value in {"∀", "forall"}:
            if (
                len(domain) > 1
                and domain[1].kind == "ident"
                and (bare := list(typed_binders(domain)))
            ):
                yield bare, False
            else:
                yield from _groups(domain[1:])
            continue
        if (
            domain[0].value in {"(", "{", "⦃", "["}
            and matching_pairs(domain).get(0) == len(domain) - 1
            and (binders := list(typed_binders(domain)))
        ):
            yield binders, domain[0].value != "("
            continue
        yield [("_", domain)], False


def domains(typ: list[Token]) -> list[tuple[str, list[Token]]]:
    """Only explicit callback inputs have a known positional order."""
    if len(typ) > 96:
        return []
    result = []
    for fields, implicit in _arrows(typ):
        if implicit or not fields:
            return []
        result.extend(fields)
    return result


def _receiver_type(typ: list[Token], owner: str, scope: ParameterScope) -> bool:
    """Dot notation inserts the receiver at its first matching explicit type."""
    if not owner or not typ:
        return False
    field = ungroup(typ)
    if not field or arrow_domains(field):
        return False
    return scope.nominal(canonical(field[0].value)).removeprefix("_root_.") == owner


def implicit_variables(tokens: list[Token]) -> set[str]:
    return {
        canonical(name) for fields, implicit in _groups(tokens) if implicit for name, _ in fields
    }


def _section(props: ParameterScope, header: list[Token]) -> list[Parameter] | None:
    """Only implicit section variables leave explicit positions unchanged."""
    if not props.variables:
        return []
    used = {first_component(canonical(t.value)) for t in header if t.kind == "ident"}
    if not props.variables.keys() & used:
        return []
    if not all(group[-1].implicit for group in props.variables.values()):
        return None
    return [
        Parameter(k, None, implicit=True, generalized=True) for k in props.variables if k in used
    ]


def _auto_bound(typ: list[Token], props: ParameterScope, local: Exports) -> str:
    """A bare, unresolved type parameter may be generalized by Lean."""
    if len(typ) == 1 and typ[0].kind == "ident":
        name = canonical(typ[0].value)
        if name not in local and name not in props.variables and props.auto_type(name):
            return name
    return ""


@dataclass
class _Binders:
    scope: ParameterScope
    owner: str
    inputs: list[Parameter]
    local: Exports = field(default_factory=dict)
    inferred: dict[str, Parameter] = field(default_factory=dict)

    def add(self, fields: list[tuple[str, list[Token]]], implicit: bool) -> None:
        domain = fields[0][1]
        if len(domain) >= 3 and domain[0].value == "@" and domain[1].value == "&":
            domain = domain[2:]
        if key := _auto_bound(domain, self.scope, self.local):
            self.inferred[key] = Parameter(key, None, implicit=True, generalized=True)
        proof = self.scope.role(domain, self.local)
        receiver = not implicit and _receiver_type(domain, self.owner, self.scope)
        decl = self.scope.binding(domain, self.local) if domain else Declaration(False)
        for label, _ in fields:
            label = canonical(label)
            self.inputs.append(Parameter(label, proof, implicit, receiver))
            if receiver:
                receiver, self.owner = False, ""
            if label != "_":
                self.local[label] = decl


def parameters(props: ParameterScope, name: str, head: list[Token], typ: list[Token]) -> Parameters:
    """Keep only positions whose order follows from the written declaration."""
    if len(head) + len(typ) > 192:
        return ()
    if head and head[-1].value in {":=", "|", "where"}:
        head = head[:-1]
    inputs = _section(props, head + typ)
    if inputs is None:
        return ()
    binders = _Binders(props, parent_name(name), inputs)
    for fields, implicit in (*_groups(head), *_arrows(typ)):
        if not fields:
            break
        binders.add(fields, implicit)
    if not any(p.proof is not None for p in inputs):
        return ()
    return *binders.inferred.values(), *inputs

"""Resolve explicit function inputs where their types were written."""

from __future__ import annotations

from typing import Protocol

from .identifiers import canonical
from .model import Token
from .names import Declaration, Exports, Parameter, Parameters


class InputScope(Protocol):
    def role(self, domain: list[Token], local: Exports) -> bool | None: ...

    def binding(self, typ: list[Token], binders: Exports) -> Declaration: ...


def local_inputs(
    scope: InputScope, fields: list[tuple[str, list[Token]]], outer: Exports
) -> tuple[Parameters, Exports]:
    """A parameter may change the sort of later inputs and the result."""
    local = dict(outer)
    inputs = []
    previous = None
    value = Declaration(False)
    role = None
    for name, domain in fields:
        if domain is not previous:
            role = scope.role(domain, local)
            value = scope.binding(domain, local)
            previous = domain
        name = canonical(name)
        inputs.append(Parameter(name, role))
        if name and name != "_":
            local[name] = value
    return tuple(inputs), local

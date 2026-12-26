"""Load the fixed CSLib interface without looking for files in the assessed project."""

from __future__ import annotations

import hashlib
import json
from functools import cache
from pathlib import Path
from typing import NamedTuple

from .names import Arity, Declaration, ModuleNames, Parameter, Shape, Uses
from .notation_forms import Form
from .precedence import Binding, Operator


def _input(p: list) -> Parameter:
    retained, defaults, inherited = p[7:] or ((), (), ())
    return Parameter(
        *p[:6],
        domain=Uses(tuple(p[6]), tuple(retained)),
        initializer=Uses(tuple(defaults), tuple(inherited)),
    )


class Interface(NamedTuple):
    imports: tuple[str, ...]
    names: ModuleNames
    digest: str


@cache
def _index() -> dict[str, list]:
    path = Path(__file__).with_name("cslib-scope.txt")
    lines = path.read_text(encoding="utf-8").splitlines()
    version, _, size = json.loads(lines[0])
    result = {name: payload for name, *payload in map(json.loads, lines[1:])}
    if version != "cslib-4.38.0-rc2" or len(result) != size:
        raise ValueError("Incomplete CSLib index")
    return result


def _shape(fields: list, implicits: list, constructor: str | None) -> Shape:
    return Shape(tuple((name, flag) for name, flag in fields), tuple(implicits), constructor)


@cache
def _entry(module: str) -> Interface:
    imports, rows, syntax, digest = _index()[module]
    names = ModuleNames()
    for (
        name,
        predicate,
        protected,
        receiver,
        arity,
        family,
        witness,
        alias,
        element,
        shape,
        pair,
        params,
    ) in rows:
        decl = Declaration(
            bool(predicate),
            protected=bool(protected),
            receiver_type=receiver,
            arity=Arity(*arity) if arity is not None else None,
            data_family=bool(family),
            witness=bool(witness),
            alias_of=alias,
            element_type=element,
            shape=_shape(*shape) if shape else None,
            components=tuple(Declaration(False, receiver_type=t) for t in pair),
            inputs=tuple(_input(p) for p in params),
        )
        names.register(name, decl, {}, True)
    for namespace, pattern, (symbol, binding, predicate), joints in syntax:
        op = Operator(tuple(symbol), Binding(*binding) if binding else None, predicate)
        names.syntax.append((namespace, Form(tuple(pattern), op, frozenset(joints))))
    return Interface(tuple(imports), names, digest)


def packaged(module: str) -> Interface | None:
    """Cache only names from the release, never submitted identifiers."""
    if module != "Cslib" and not module.startswith("Cslib/"):
        return None
    return _entry(module) if module in _index() else None


def verified(module: str, text: str) -> bool:
    """Only exact release text can authorize the corresponding extension semantics."""
    if not module.startswith("Cslib/") or module not in _index():
        return False
    return hashlib.sha256(text.encode("utf-8")).hexdigest() == _index()[module][-1]

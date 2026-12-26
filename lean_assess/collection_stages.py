"""Pass a known element type from one application group or pipe stage to the next."""

from __future__ import annotations

from .application_terms import Call, atomic_arguments, atoms
from .applications import BOUNDARY
from .collection_types import method_owner, transformed
from .identifiers import canonical, parent_name
from .mapped_types import TRANSFORMS
from .names import Declaration
from .receiver_values import piped_owner
from .records import Projection


def step(n: Projection, base: Declaration, member: int, end: int) -> Declaration | None:
    """Only read the new method. The caller has already identified its receiver."""
    if not 0 < end - member <= 96:
        return None
    key = canonical(n.tokens[member].value)
    if n.tokens[member - 1].value == ".":
        base = method_owner(n.scope_at(member), base, key)
    name = key.removeprefix(parent_name(key) + ".")
    term = n.tokens[member + 1 : end]
    args = atoms(term)
    if not atomic_arguments(args):
        return None
    scope = n.scope_at(member)
    method = scope._project(base, name)
    local = n.visible_types(term, member + 1)
    return transformed(scope, local, Call(name, args, False), method, base)


def _prefix(n: Projection, base: Declaration, first: int) -> bool:
    """List.map f takes its list last. Check the resolved method, not just its name."""
    target = n.tokens[first]
    if target.kind != "ident":
        return False
    key = canonical(target.value)
    scope = n.scope_at(first)
    method = scope._head(key, n.visible_types([target], first))
    if id(method) not in TRANSFORMS or method is not scope._project(
        base, key.removeprefix(parent_name(key) + ".")
    ):
        return False
    visible = [p for p in method.inputs if not p.implicit]
    return bool(visible and visible[-1].receiver)


class Stages:
    def __init__(self, n: Projection, openers: dict[int, int]):
        self.n = n
        self.openers = openers
        self.outputs: dict[int, tuple[int, Declaration]] = {}
        self.prefixes: dict[int, Declaration] = {}

    def _start(self, start: int, pipe: int) -> int:
        """Do not cross into another argument or an enclosing pipe."""
        i = pipe
        while i > start and pipe - i < 96:
            if self.n.tokens[i - 1].value in BOUNDARY or self.n.tokens[i - 1].value == "|>":
                break
            i = self.openers.get(i - 1, i - 1)
        return i if 0 < pipe - i <= 96 else pipe

    def advance(self, start: int, pipe: int) -> Declaration | None:
        """A saved stage is usable only by its immediate successor."""
        t = self.n.tokens
        first = self._start(start, pipe)
        if first >= pipe or self.n.scope_at(first).notation.defines("|"):
            return None
        if previous := self.outputs.get(first - 1):
            owner = step(self.n, previous[1], previous[0], pipe)
        elif first > start and t[first - 1].value == "|>":
            # A previous expression with an unknown result cannot
            # establish the receiver just from the following function.
            return None
        else:
            owner = piped_owner(self.n, first, pipe)
        if not owner or not owner.components:
            return None
        if t[pipe + 1].value == ".":
            self.outputs[pipe] = pipe + 2, owner
            return owner if previous else None
        if _prefix(self.n, owner, pipe + 1):
            self.outputs[pipe] = pipe + 1, owner
            self.prefixes[pipe + 1] = owner
        return None

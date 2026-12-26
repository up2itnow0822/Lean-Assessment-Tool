"""Track the element type through selectors on a literal or a local sequence."""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from .application_terms import Call, application, atomic_arguments
from .application_terms import operands as arguments
from .identifiers import canonical, components, first_component
from .mapped_wrappers import available
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .operand_types import Operand, Pattern, layouts, operands
from .prop_types import PropNames
from .sequence_literals import index_at, opener
from .type_terms import matching_pairs


def selector_head(term: list[Token]) -> list[Token]:
    """Read (xs.headD) and (xs.head?).getD as selectors on xs."""
    if not term or term[0].value != "(":
        return term
    end = matching_pairs(term).get(0, len(term))
    if end != 2 or term[1].kind != "ident" or end + 1 >= len(term):
        return term
    head = term[1]
    rest = term[end + 1 :]
    if len(rest) > 1 and rest[0].value == "." and rest[1].kind == "ident":
        head = replace(head, value=head.value + "." + rest[1].value, end=rest[1].end)
        rest = rest[2:]
    return [head, *rest]


def through_alias(
    term: list[Token], name: str, source: list[Token], pos: int
) -> list[Token] | None:
    """Preserve a selector while following an alias back into its defining scope."""
    if not source:
        return None
    path = canonical(term[pos].value)[len(name) :]
    # A grouped receiver followed by a selector belongs to the saved
    # function. Preserve the complete receiver, including its callback.
    if not path and source[0].value == "(":
        end = matching_pairs(source).get(0)
        if end and end + 2 < len(source) and source[end + 1].value == ".":
            return [*term[:pos], *source, *term[pos + 1 :]]
    if source[0].kind != "ident" or opener(source):
        return None
    if len(source) > 1 and (path or not atomic_arguments(arguments(source[1:]))):
        return None
    head = replace(term[pos], value=canonical(source[0].value) + path)
    return [*term[:pos], head, *source[1:], *term[pos + 1 :]]


def _element_type(owner: str | None, shape: Shape) -> FieldType:
    """An empty owner means a getter has already selected the element."""
    if owner is None:
        return ""
    if not owner:
        return shape
    return shape.sequence[1] if shape.sequence and shape.sequence[0] == owner else ""


def _variable(parts: list[Operand], receiver: list[Token]) -> int | None:
    source = next((p.typ for p in parts if p.term is receiver), None)
    if isinstance(source, Pattern) and len(source.args) == 1 and isinstance(source.args[0], int):
        return source.args[0]
    return None


@dataclass(slots=True)
class SequenceSelection:
    scope: PropNames
    env: Exports
    term: list[Token]
    defaults: list[list[Token]] = field(default_factory=list, init=False)

    def _step(self, owner: str, name: str, args: list[list[Token]]) -> str | None:
        """Match a complete method in the pinned signature, including its other arguments."""
        key = owner + "." + name
        sig = layouts().get(key)
        if not sig or not available(self.scope, self.env, "_root_." + key):
            return None
        receiver = self.term[:1]
        parts = operands(sig, Call(key, args, False), receiver)
        if (element := _variable(parts, receiver)) is None:
            return None
        if sig.result == element:
            self.defaults.extend(p.term for p in parts if not p.implicit and p.typ == element)
            return ""
        if isinstance(sig.result, Pattern) and sig.result.args == (element,):
            return sig.result.owner
        return None

    def _converted(self, owner: str, path: str, args: list[list[Token]]) -> str | None:
        labels = list(components(path)) if path else []
        if not labels and args:
            return None
        for i, label in enumerate(labels):
            dest = self._step(owner, label, args if i + 1 == len(labels) else [])
            if dest is None:
                return None
            owner = dest
        return owner

    def _method(self, owner: str, pos: int, path: str) -> str | None:
        args: list[list[Token]] = []
        if pos < len(self.term):
            if not path or not (call := application(self.term[pos - 1 :])):
                return None
            if not atomic_arguments(call.args):
                return None
            args = call.args
        return self._converted(owner, path, args)

    def _index(self, end: int, shape: Shape) -> FieldType:
        """Read only a complete index. A marker must touch the closing bracket."""
        if self.scope.competing("instance GetElem") or self.scope.operator_override("["):
            return ""
        if end == len(self.term):
            return shape
        if self.term[end - 1].end != self.term[end].start:
            return ""
        marker = self.term[end].value
        if marker == "!":
            return shape if end + 1 == len(self.term) else ""
        if marker != "?" or self.scope.competing("instance GetElem?"):
            return ""
        if end + 1 == len(self.term):
            return _element_type("Option", shape)
        if end + 2 >= len(self.term) or self.term[end + 1].value != ".":
            return ""
        path = canonical(self.term[end + 2].value)
        return _element_type(self._method("Option", end + 3, path), shape)

    def element(self, owner: str, pos: int, path: str, shape: Shape) -> FieldType:
        pairs = matching_pairs(self.term)
        if index_at(self.term, pairs, pos):
            if self._converted(owner, path, []) not in {"List", "Array", "Vector"}:
                return ""
            return self._index(pairs[pos] + 1, shape)
        return _element_type(self._method(owner, pos, path), shape)

    def bound(self, receiver: Declaration | None, key: str, shape: Shape) -> Shape | None:
        """Recover the layout of a local collection from a selector rooted in its name."""
        if not receiver or not self.term or self.term[0].kind != "ident":
            return None
        name = canonical(self.term[0].value)
        if first_component(name) != key:
            return None
        owner = receiver.receiver_type.removeprefix("_root_.")
        if item := self.element(owner, 1, name[len(key) + 1 :], shape):
            return Shape((), constructor=None, sequence=(owner, item))
        return None

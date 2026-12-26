"""Read record labels, updates and nested assignments inside a value."""

from collections.abc import Callable

from .identifiers import canonical, components
from .model import Token
from .names import Parameter, Shape
from .records import Projection
from .sequence_literals import opener
from .syntax import outer_indices
from .type_terms import group_indices
from .value_scope import literal_type


def update_start(t: list[Token], first: int, end: int) -> int:
    """Skip the source expression of an update, including grouped applications."""
    for i in outer_indices(t, first):
        if i >= end or t[i].value in {":=", ",", ";", "|"}:
            break
        if t[i].value == "with":
            return i + 1
    return first


def resolve_path(
    fields: dict[str, Parameter], key: str, expand: Callable[[Shape], tuple[Parameter, ...]]
) -> Parameter | None:
    """In `route.miles := n` the type of miles belongs to route."""
    if key in fields:
        return fields[key]
    path = components(key)
    slot = fields.get(canonical(next(path, "")))
    for depth, label in enumerate(path):
        if not slot or not slot.shape or depth >= 12:
            return None
        shape = slot.shape.named or slot.shape
        slot = next((v for v in expand(shape) if v.name == canonical(label)), None)
    return slot


def project_elements(n: Projection, i: int, end: int, sequence: tuple[str, Shape]) -> None:
    """The element shape is local to each complete literal element."""
    name, shape = sequence
    if name == "Option":
        if n.tokens[i].value in {"some", "Option.some", "_root_.Option.some"}:
            n.argument(i + 1, end, False, shape)
        return
    bracket = opener(n.tokens, i)
    if bracket >= end or n.tokens[bracket].value != "[" or n.pairs.get(bracket) != end - 1:
        return
    marker = n.tokens[i].value if i < bracket else ""
    owner = literal_type(n.scope_at(i), marker)
    if not owner or owner.receiver_type != "_root_." + name:
        return
    start = bracket + 1
    for j in group_indices(n.tokens, n.pairs, start, end - 1) + [end - 1]:
        if j == end - 1 or n.tokens[j].value == ",":
            n.argument(start, j, False, shape)
            start = j + 1

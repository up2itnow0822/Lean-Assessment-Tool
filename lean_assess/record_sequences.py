"""Track the element type through selectors on a literal or a local sequence."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import NamedTuple

from .application_terms import Call, application, atomic_arguments, outer_pipes
from .application_terms import operands as arguments
from .case_terms import Arm, pattern_label, pattern_parts, separate
from .identifiers import canonical, components, first_component
from .mapped_wrappers import available, unwrapped
from .model import Token
from .names import Declaration, Exports, FieldType, Shape
from .operand_types import Operand, Pattern, layouts, operands
from .operator_results import numeral
from .prop_types import PropNames
from .record_calls import bare_value, is_product_projection, staged_call
from .sequence_literals import index_at, indices, opener
from .type_terms import matching_pairs, ungroup
from .value_scope import literal_receiver


def selector_head(scope: PropNames, env: Exports, term: list[Token]) -> list[Token]:
    """Keep a grouped name or a core identity attached to its following selectors."""
    if not any(t.value == "(" for t in term):
        return term
    pairs = matching_pairs(term)
    first = 0 if scope.operator_override("|>") else outer_pipes(term, pairs)[0] + 1
    if first >= len(term) or term[first].value != "(":
        return term
    end = pairs.get(first, len(term))
    if end + 1 >= len(term):
        return term
    inner = bare_value(scope, env, term[first + 1 : end])
    if len(inner) != 1 or inner[0].kind != "ident":
        return term
    head = replace(inner[0], end=term[end].end)
    rest = term[end + 1 :]
    if len(rest) > 1 and rest[0].value == "." and rest[1].kind == "ident":
        head = replace(head, value=head.value + "." + rest[1].value, end=rest[1].end)
        rest = rest[2:]
    return [*term[:first], head, *rest]


class Initializer(NamedTuple):
    name: str
    rhs: list[Token]
    env: Exports
    typ: list[Token]
    header: list[Token]


Stack = tuple[Initializer, ...]
Step = str | int
Selection = tuple[str, list[Step]]


def pattern_scope(arm: Arm, env: Exports, bound: Exports) -> Stack:
    """A pair pattern can rename a getter before its captured element has a type."""
    aliases: dict[str, list[Token]] = {}
    source = ungroup(arm.subjects[0])
    tag, fields = pattern_parts(arm.alternatives[0][0])
    if not arm.annotations and tag == "," and len(fields) == 2 and len(source) == 1:
        base = source[0]
        if base.kind == "ident" and first_component(canonical(base.value)) not in bound:
            for part, label in zip(fields, (".fst", ".snd"), strict=True):
                if name := pattern_label(ungroup(part)):
                    aliases[canonical(name.value)] = [replace(base, value=base.value + label)]
    return tuple(Initializer(k, aliases.get(k, []), env, [], []) for k in bound)


def _index_step(scope: PropNames, head: list[Token]) -> Step | None:
    if scope.competing("instance GetElem") or scope.operator_override("["):
        return None
    pairs = matching_pairs(head)
    if next(indices(head, pairs, 1), None) != (len(head), ""):
        return None
    index = ungroup(head[2 : pairs[1]])
    if numeral(scope, index) and len(index[0].value) <= 9:
        return int(index[0].value.replace("_", ""))
    return "[]"


def _receiver(scope: PropNames, env: Exports, head: list[Token]) -> Selection | None:
    if not head or head[0].kind != "ident":
        return None
    name = canonical(head[0].value)
    key = first_component(name)
    if len(head) == 1:
        labels = list(components(name[len(key) + 1 :]))
        return (key, [*labels]) if all(s in {"fst", "snd"} for s in labels) else None
    if (call := application(head)) and (selected := _product(scope, env, call)):
        return selected
    if name == key + ".head" and len(arguments(head[1:])) == 1:
        return key, ["List.head"]
    step = _index_step(scope, head)
    return (name, [step]) if step is not None else None


def _product(scope: PropNames, env: Exports, call: Call) -> Selection | None:
    if call.explicit or len(call.args) != 1 or not is_product_projection(call.name):
        return None
    arg = bare_value(scope, env, call.args[0])
    if len(arg) == 1 and arg[0].kind == "ident" and available(scope, env, call.name):
        return canonical(arg[0].value), [call.name.rpartition(".")[-1]]
    return None


def _projection(scope: PropNames, env: Exports, head: list[Token]) -> Selection | None:
    """Preserve each projection after the initial receiver or index proof."""
    head = selector_head(scope, env, head)
    suffix: list[Step] = []
    while len(head) > 2 and head[-2].value == "." and head[-1].value in {"1", "2", "fst", "snd"}:
        suffix.append(head[-1].value)
        head = ungroup(head[:-2])
    if not (base := _receiver(scope, env, head)):
        return None
    name, labels = base
    path = labels + suffix[::-1]
    return (name, path) if path else None


def _tuple_part(source: list[Token], label: Step) -> list[Token]:
    """The second field of a triple is the pair of remaining entries."""
    parts = separate(source)
    if len(parts) < 2 or not all(parts):
        return []
    return parts[0] if label in {"1", "fst"} else source[len(parts[0]) + 1 :]


def _member(scope: PropNames, env: Exports, label: Step, source: list[Token]) -> list[Token]:
    """Select an actual stored expression, never an arbitrary collection element."""
    if label in {"1", "2", "fst", "snd"}:
        return _tuple_part(source, label)
    if not (literal := literal_receiver(scope, source)):
        return []
    owner = literal.receiver_type.removeprefix("_root_.")
    if label == "List.head" and (owner != "List" or not available(scope, env, "_root_.List.head")):
        return []
    items = unwrapped(scope, env, source, owner)
    if isinstance(label, int):
        return items[label] if label < len(items) else []
    return items[0] if items and (len(items) == 1 or label == "List.head") else []


def _select(scope: PropNames, env: Exports, path: list[Step], source: list[Token]) -> list[Token]:
    for label in path:
        source = _member(scope, env, label, ungroup(source))
        if not source:
            break
    return ungroup(source)


def stored_selection(
    scope: PropNames, stack: Stack, i: int, source: list[Token]
) -> tuple[int, list[Token]]:
    """In let h := g.1, restore the scope of g before resuming h's call."""
    if selected := _projection(scope, stack[i].env, source):
        name, path = selected
        for j in range(i - 1, -1, -1):
            item = stack[j]
            if item.name != name:
                continue
            if item.typ or item.header:
                break
            if picked := _select(scope, item.env, path, item.rhs):
                return j, picked
            break
    return i, source


def selected_call(
    scope: PropNames, env: Exports, term: list[Token], source: list[Token], name: str
) -> tuple[list[Token], list[Token], int] | None:
    """Keep the original operands and pipes when selecting a stored callable."""
    if not (stage := staged_call(scope, term)):
        return None
    head, args = stage
    selected = _projection(scope, env, ungroup(head))
    if len(args) > 1 and (not selected or selected[0] != name):
        head = head + args[0]
        selected = _projection(scope, env, head)
    if not selected or selected[0] != name:
        return None
    if not (picked := _select(scope, env, selected[1], source)):
        return None
    pos = term.index(head[0])
    alias = replace(head[0], value=name, kind="ident", end=head[-1].end)
    resumed = [*term[:pos], alias, *term[pos + len(head) :]]
    return picked, resumed, pos


def _grouped(source: list[Token]) -> bool:
    """A grouped receiver can supply a selector or a partially applied function."""
    if source[0].value != "(":
        return False
    after = matching_pairs(source).get(0, len(source)) + 1
    return after < len(source) and (
        source[after].value == "." or atomic_arguments(arguments(source[after:]))
    )


def through_alias(
    term: list[Token], name: str, source: list[Token], pos: int
) -> list[Token] | None:
    """Preserve a selector while following an alias back into its defining scope."""
    if not source:
        return None
    path = canonical(term[pos].value)[len(name) :]
    if not path and _grouped(source):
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

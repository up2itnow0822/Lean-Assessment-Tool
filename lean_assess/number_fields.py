"""Follow the result type of a projection without evaluating its contents.

A pair has two independent types. List and Option instead share one
element type with a fallback supplied to getD. Keep the same constraints
for field syntax, a named argument and an ordinary prefix call.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass

from .application_terms import atoms, placeholder
from .case_terms import separate
from .identifiers import canonical
from .model import Token
from .names import TypeSlot
from .sequence_literals import PREFIXES, opener
from .type_arguments import matched_operands, partition_arguments, signature_of
from .type_terms import matching_pairs


@dataclass(frozen=True)
class Fields:
    owner: str
    parts: tuple[State, ...]


# True is an open type and False means it has already been determined.
State = bool | Fields
Inspect = Callable[[list[Token]], State]

_PRODUCTS = {"Prod", "PProd", "MProd"}
_COLLECTIONS = {"List", "Array", "Option"}
_WRAPPERS = {"PLift", "ULift"}
_OWNERS = _PRODUCTS | _COLLECTIONS | _WRAPPERS
_ELEMENT = {"head!", "get!", "getLast!", "headD", "getD", "getLastD", "back!"}
_OPTIONAL = {"head?", "getLast?", "get?", "back?"}
_PRESERVE = {"reverse", "tail", "drop", "take", "dropLast", "eraseIdx"}


def _together(left: State, right: State, memo: dict[tuple[int, int], State] | None = None) -> State:
    """Unify matching components. A concrete element constrains the whole list."""
    if left is True:
        return right
    if right is True:
        return left
    if (
        isinstance(left, Fields)
        and isinstance(right, Fields)
        and left.owner == right.owner
        and len(left.parts) == len(right.parts)
    ):
        # Local aliases can share whole subtrees. A pair of nodes should
        # only be compared once, even in `let p := (q, q); (p, p)`.
        if memo is None:
            memo = {}
        key = id(left), id(right)
        if key not in memo:
            pairs = zip(left.parts, right.parts, strict=True)
            memo[key] = Fields(left.owner, tuple(_together(a, b, memo) for a, b in pairs))
        return memo[key]
    return False


def common(items: Iterator[State]) -> State:
    result: State = True
    for item in items:
        result = _together(result, item)
        if result is False:
            break
    return result


def _cons(value: State, tail: State) -> State:
    if isinstance(tail, Fields) and tail.owner == "List":
        return Fields("List", (_together(value, tail.parts[0]),))
    return False


def _sequences(term: list[Token], inspect: Inspect) -> State | None:
    parts = separate(term, "::")
    if len(parts) > 1:
        result = inspect(parts[-1])
        for head in reversed(parts[:-1]):
            result = _cons(inspect(head), result)
        return result
    parts = separate(term, "++")
    if len(parts) > 1:
        # HAppend can wait on its other operand before assigning a
        # result. All concrete collection inputs close the type.
        values = [inspect(p) for p in parts]
        if all(isinstance(v, Fields) and v.owner == "List" for v in values):
            return Fields(
                "List", (any(v.parts[0] is True for v in values if isinstance(v, Fields)),)
            )
    return None


def literal(term: list[Token], inspect: Inspect) -> State | None:
    """Only a literal occupying the entire operand determines its outer shape."""
    start = opener(term)
    if (
        len(term) > start
        and term[start].value == "["
        and matching_pairs(term).get(start) == len(term) - 1
    ):
        terms = separate(term[start + 1 : -1])
        item = common(inspect(t) for t in terms if t)
        return Fields(PREFIXES.get(term[0].value, "List"), (item,))
    return _product_or_sequence(term, inspect)


def _product_or_sequence(term: list[Token], inspect: Inspect) -> State | None:
    if "," in {token.value for token in term} and len(items := separate(term)) > 1:
        result = Fields("Prod", (inspect(items[-2]), inspect(items[-1])))
        for value in reversed(items[:-2]):
            result = Fields("Prod", (inspect(value), result))
        return result
    if any(t.value in {"::", "++"} for t in term):
        return _sequences(term, inspect)
    return None


def _arrays(args: list[list[Token]]) -> list[list[Token]]:
    """Join an adjacent literal prefix and [ into one positional argument."""
    joined: list[list[Token]] = []
    for arg in args:
        if (
            joined
            and len(joined[-1]) == 1
            and joined[-1][0].value in PREFIXES
            and arg
            and arg[0].value == "["
            and joined[-1][0].end == arg[0].start
        ):
            joined[-1] = joined[-1] + arg
        else:
            joined.append(arg)
    return joined


def _receiver(owner: str, name: str) -> int:
    """List.take and Array.take put their collection in different positions."""
    return int(name == "map" or (owner == "List" and name in {"take", "drop"}))


def _arguments(
    owner: str, name: str, args: list[list[Token]], explicit: bool, method: bool = False
) -> tuple[list[list[Token]], set[str]]:
    """Match labels once, excluding the receiver already supplied by field notation."""
    args = _arrays(args)
    if sig := signature_of(f"{owner}.{name}", None):
        slots = sig.slots
    elif owner in _PRODUCTS and name in {"fst", "snd"}:
        # Projections with two independent types are omitted by the
        # single-result argument index.
        slots = (TypeSlot("α", True), TypeSlot("β", True), TypeSlot("self", False))
    else:
        named, positional = partition_arguments(args)
        return [*positional, *named.values()], set()
    if method:
        written = [i for i, s in enumerate(slots) if not s.implicit]
        at = _receiver(owner, name)
        if at < len(written):
            i = written[at]
            slots = slots[:i] + slots[i + 1 :]
    values = []
    fixed = set()
    for slot, arg in matched_operands(slots, args, explicit):
        if not slot.implicit:
            values.append(arg)
        elif not placeholder(arg):
            fixed.add(slot.name)
    return values, fixed


def _part(value: Fields, name: str, args: list[list[Token]], inspect: Inspect) -> State:
    parts = value.parts
    if value.owner in _PRODUCTS and len(parts) == 2:
        if name in {"1", "fst"}:
            return parts[0]
        if name in {"2", "snd"}:
            return parts[1]
    if name == "down" and value.owner in _WRAPPERS:
        return parts[0]
    if value.owner not in _COLLECTIONS:
        return False
    return _access(value, name, args, inspect)


def _access(value: Fields, name: str, args: list[list[Token]], inspect: Inspect) -> State:
    if name in _PRESERVE:
        return value
    if name == "toArray" and value.owner == "List":
        return Fields("Array", value.parts)
    if name == "toList" and value.owner == "Array":
        return Fields("List", value.parts)
    if name in _OPTIONAL:
        return Fields("Option", value.parts)
    if name in _ELEMENT:
        if not name.endswith("D"):
            return value.parts[0]
        return _together(value.parts[0], inspect(args[-1])) if args else False
    return False


@dataclass
class Methods:
    inspect: Inspect
    transform: Callable[[list[Token], State], State]

    def _select(self, value: Fields, name: str, args: list[list[Token]], fixed: set[str]) -> State:
        if name == "map" and value.owner in _COLLECTIONS and len(args) == 1:
            if "β" in fixed:
                return False
            element = False if "α" in fixed else value.parts[0]
            return Fields(value.owner, (self.transform(args[0], element),))
        if ("β" if name in {"snd", "2"} else "α") in fixed:
            return False
        return _part(value, name, args, self.inspect)

    def project(self, value: State, method: str, args: list[list[Token]]) -> State:
        """Only the final selection in p.fst.getD consumes trailing arguments."""
        names = method.split(".", 32)
        for i, name in enumerate(names):
            if not isinstance(value, Fields):
                return value
            values, fixed = (
                _arguments(value.owner, name, args, False, True)
                if args and i == len(names) - 1
                else ([], set())
            )
            value = self._select(value, name, values, fixed)
        return value

    def _create(
        self, owner: str, name: str, values: list[list[Token]], fixed: set[str]
    ) -> State | None:
        if name == "mk" and owner in _PRODUCTS and len(values) == 2:
            parts = tuple(
                False if k in fixed else self.inspect(v)
                for k, v in zip(("α", "β"), values, strict=True)
            )
            return Fields(owner, parts)
        if name in {"up", "some", "singleton", "replicate"}:
            return Fields(owner, (False if "α" in fixed else self.inspect(values[-1]),))
        if owner == "List" and name == "cons" and len(values) == 2:
            return (
                False if "α" in fixed else _cons(self.inspect(values[0]), self.inspect(values[1]))
            )
        return None

    def prefix(self, op: str, args: list[list[Token]], explicit: bool) -> State | None:
        """Use the same receiver, slots and projections for an ordinary prefix call."""
        if op == "some":
            op = "Option.some"
        owner, _, name = op.rpartition(".")
        if owner not in _OWNERS:
            return None
        values, fixed = _arguments(owner, name, args, explicit)
        if not values:
            return False
        created = self._create(owner, name, values, fixed)
        if created is not None:
            return created
        if name not in _ELEMENT | _OPTIONAL | _PRESERVE | {
            "fst",
            "snd",
            "down",
            "toList",
            "toArray",
            "map",
        }:
            return None
        index = _receiver(owner, name)
        if index >= len(values):
            return False
        value = self.inspect(values.pop(index))
        return self._select(value, name, values, fixed) if isinstance(value, Fields) else False

    def dotted(self, term: list[Token], outer: list[int]) -> State | None:
        """Read the last selector first. Earlier selectors belong to the receiver."""
        for i in reversed(outer):
            if term[i].value != "." or i == 0 or i + 1 >= len(term):
                continue
            end = i - 1 if term[i - 1].value == "|>" else i
            return self.project(
                self.inspect(term[:end]), canonical(term[i + 1].value), atoms(term[i + 2 :])
            )
        return None

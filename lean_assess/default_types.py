"""Follow inferred arguments in ordinary dependent types without executing Lean.

In `(n : Nat) (k : Nat := n) (ok : k = 7)`, the domain of ok contains
`@Eq (optParam Nat n) k 7`. It depends on n, even if a later call supplies
k explicitly. In `@Eq Nat k 7` the type argument is already fixed. The
distinction matters when supplying only ok and saving the resulting function.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass

from .domain_names import free_references
from .identifiers import canonical
from .model import Token
from .names import Declaration
from .syntax import FUN_ARROWS, LOCAL_BINDINGS, QUANTIFIERS
from .type_arguments import Context, flexible, project_operands
from .type_terms import ARROWS, group_indices, lambda_arrow, let_parts, matching_pairs, ungroup

# Init/Notation.lean and Lean/Elab/Extra.lean elaborate binary relations
# differently from ordinary prefix applications and heterogeneous arithmetic.
_LOGIC = ARROWS | {"∧", "∨", "↔", "&&", "||"}
_COMPARE = {"=", "≠", "<", ">", "≤", "≥", "<=", ">=", "==", "!="}
_OPERANDS = {
    "+",
    "-",
    "*",
    "/",
    "%",
    "^",
    "++",
    "&&&",
    "|||",
    "^^^",
    "<<<",
    ">>>",
    "∈",
    "∉",
    "≍",
    "•",
    "::",
}
_SHARED = {"Eq", "Ne", "LT.lt", "LE.le", "GT.gt", "GE.ge", "BEq.beq", "bne", "Dvd.dvd"}
_INDEPENDENT = {
    "HEq",
    "HAdd.hAdd",
    "HSub.hSub",
    "HMul.hMul",
    "HDiv.hDiv",
    "HMod.hMod",
    "HPow.hPow",
    "HAppend.hAppend",
    "Membership.mem",
}
_CONSTRUCTORS = {"id", "some", "Option.some", "Prod.mk", "Sum.inl", "Sum.inr", "List.cons"}
_MINMAX = {"min", "max", "Min.min", "Max.max"}


def _split(term: list[Token], cuts: list[int]) -> Iterator[list[Token]]:
    first = 0
    for cut in cuts:
        yield term[first:cut]
        first = cut + 1
    yield term[first:]


def _atoms(term: list[Token]) -> list[list[Token]]:
    pairs = matching_pairs(term)
    return [term[i : pairs.get(i, i) + 1] for i in group_indices(term, pairs, 0, len(term))]


def _spine(term: list[Token]) -> list[list[Token]]:
    """Flatten grouped callees only. Never ungroup an operand into multiple arguments."""
    args = _atoms(term)
    while args and args[0][0].value == "(" and len(args[0]) > 1:
        inside = ungroup(args[0])
        if not inside or inside[0].value in {"fun", "λ"}:
            break
        args[:1] = _atoms(inside)
    return args


def _application(args: list[list[Token]]) -> tuple[str, bool]:
    """Consume the callee and a type argument if the caller fixed it."""
    explicit = args[0][0].value == "@"
    if explicit:
        args.pop(0)
    if not args:
        return "", False
    name = canonical(args.pop(0)[0].value).removeprefix("_root_.")
    if explicit and args:
        return name, not flexible(args.pop(0))
    if args and len(args[0]) > 4 and args[0][2].value == ":=":
        label = args[0][1].value
        other = {"Sum.inl": "β", "Sum.inr": "α"}.get(name)
        value = args.pop(0)[3:-1]
        return name, label != other and not flexible(value)
    return name, False


def _shared(args: list[list[Token]]) -> Iterator[tuple[list[Token], Context]]:
    context = Context.INFER
    for arg in args:
        yield arg, context
        if not flexible(arg):
            context = Context.FIXED


def _ordinary(
    name: str, args: list[list[Token]], context: Context
) -> Iterator[tuple[list[Token], Context]]:
    if name in _SHARED or (name in _MINMAX and context != Context.FIXED):
        yield from _shared(args)
        return
    if name in _INDEPENDENT or (name in _CONSTRUCTORS and context != Context.FIXED):
        mode = Context.INFER
    elif name in {"List.length", "Option.isSome", "Option.isNone", "Array.size"}:
        mode = Context.OPEN
    elif name == "List.replicate" and args and context != Context.FIXED:
        yield args.pop(0), Context.FIXED
        mode = Context.INFER
    else:
        mode = Context.FIXED
    for arg in args:
        yield arg, mode


def _pipe(term: list[Token], outer: list[int]) -> list[list[Token]]:
    """Place the piped operand after any arguments written with its callee."""
    right = next((i for i in reversed(outer) if term[i].value == "|>"), None)
    if right is not None:
        if 0 < right < len(term) - 1:
            return [*_spine(term[right + 1 :]), term[:right]]
        return []
    left = next(i for i in outer if term[i].value in {"<|", "$"})
    if 0 < left < len(term) - 1:
        return [*_spine(term[:left]), term[left + 1 :]]
    return []


def _local_operand(head: list[Token]) -> bool:
    """Peel repeated checks of the same local, including ((k : Nat) : Nat)."""
    simple = ungroup(head)
    while len(simple) > 2:
        stop = matching_pairs(simple).get(0, 0) + 1
        if stop >= len(simple) or simple[stop].value != ":":
            break
        simple = ungroup(simple[:stop])
    return len(simple) == 1 and simple[0].kind == "ident"


def _ascribed(
    term: list[Token], colon: int, context: Context
) -> Iterator[tuple[list[Token], Context]]:
    """Checking a local against Nat does not replace its actual type.

    A written type does constrain a polymorphic application such as id k.
    A placeholder leaves the type open to inference.
    """
    head, typ = term[:colon], term[colon + 1 :]
    yield typ, Context.OPEN
    bare = _local_operand(head)
    yield head, context if bare or flexible(typ) else Context.FIXED


def _if_terms(
    term: list[Token], outer: list[int], context: Context
) -> Iterator[tuple[list[Token], Context]]:
    cuts = [i - 1 for i in outer if term[i].value in {"then", "else"}]
    parts = list(_split(term[1:], cuts))
    yield parts[0], Context.OPEN
    if context == Context.FIXED:
        for item in parts[1:]:
            yield item, context
    else:
        yield from _shared(parts[1:])


def _binding(
    term: list[Token], outer: list[int], context: Context
) -> Iterator[tuple[list[Token], Context]]:
    head = term[0].value
    if head in LOCAL_BINDINGS:
        if parsed := let_parts(term):
            _, _, typ, value, body = parsed
            yield typ, Context.OPEN
            yield value, Context.FIXED if typ else Context.INFER
            yield body, context
    elif head == "show":
        sep = next((i for i in outer if term[i].value == "from"), len(term))
        yield term[1:sep], Context.OPEN
        yield term[sep + 1 :], Context.FIXED
    else:
        sep = next((i for i in outer if term[i].value in FUN_ARROWS | {","}), len(term))
        yield term[1:sep], Context.OPEN
        yield term[sep + 1 :], Context.OPEN


def _formal(term: list[Token], names: set[str]) -> str:
    bare = ungroup(term)
    if len(bare) != 1:
        return ""
    key = canonical(bare[0].value)
    return key if key in names else ""


def _comparison_formals(body: list[Token], names: set[str]) -> set[str] | None:
    groups = group_indices(body, matching_pairs(body), 0, len(body))
    if any(body[i].value in _LOGIC for i in groups):
        return None
    operator = next((i for i in groups if body[i].value in _COMPARE), None)
    if not operator:
        return None
    left, right = body[:operator], body[operator + 1 :]
    if key := _formal(left, names):
        other = _formal(right, names)
        if other:
            return {key, other}
        return {key} if flexible(right) else set()
    if flexible(left) and (key := _formal(right, names)):
        return {key}
    return None


def _inferred_formals(body: list[Token], names: set[str], context: Context) -> set[str]:
    """A type can be fixed within the lambda before the operand is supplied.

    In fun z => z = (7 : Nat) the body fixes z to Nat. With z = 7 or
    7 = z the numeral leaves a shared type to be filled by the caller.
    """
    if not names or any(t.value in {"fun", "λ"} for t in body):
        return set()
    body = ungroup(body)
    if local := _formal(body, names):
        return {local} if context != Context.FIXED else set()
    if (shared := _comparison_formals(body, names)) is not None:
        return shared
    return retained_types(body, names)


def _lambda(
    head: list[Token], args: list[list[Token]], context: Context
) -> Iterator[tuple[list[Token], Context]]:
    """Read the body in its own scope, then pass types through its untyped binders."""
    arrow = lambda_arrow(head)
    if not arrow:
        return
    names = [canonical(p[0].value) if len(p) == 1 else "" for p in _atoms(head[1:arrow])]
    body = head[arrow + 1 :]
    yield body, context
    bound = {
        canonical(t.value) for t, after in zip(body, body[1:], strict=False) if after.value == ":"
    }
    inferred = _inferred_formals(body, set(names) - bound - {"", "_"}, context)
    yield from _actuals(args, names, inferred, {key for _, key in free_references(body)})


def _actuals(
    args: list[list[Token]], names: list[str], inferred: set[str], used: set[str]
) -> Iterator[tuple[list[Token], Context]]:
    group = Context.INFER
    for i, arg in enumerate(args):
        if i < len(names) and names[i] and names[i] not in used:
            continue
        if i >= len(names) or names[i] not in inferred:
            yield arg, Context.FIXED
        else:
            yield arg, group
            if not flexible(arg):
                group = Context.FIXED


def _items(
    term: list[Token], context: Context, shared: bool
) -> Iterator[tuple[list[Token], Context]]:
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    items = list(_split(term, [i for i in outer if term[i].value == ","]))
    if shared and context != Context.FIXED:
        yield from _shared(items)
    else:
        for item in items:
            yield item, Context.FIXED if context == Context.FIXED else Context.INFER


@dataclass
class _Operands:
    resolve: Callable[[str], Declaration] | None

    def _declared(
        self, args: list[list[Token]], context: Context
    ) -> Iterator[tuple[list[Token], Context]] | None:
        """A project declaration takes precedence over a familiar spelling."""
        explicit = args[0][0].value == "@"
        first = int(explicit)
        if not self.resolve or first >= len(args) or args[first][0].kind != "ident":
            return None
        name = canonical(args[first][0].value)
        declaration = self.resolve(name)
        arguments = args[first + 1 :]
        if declaration.type_arguments:
            return project_operands(declaration.type_arguments, arguments, context, explicit)
        if declaration.arity:
            return ((arg, Context.FIXED) for arg in arguments)
        return None

    def _arguments(
        self, args: list[list[Token]], context: Context
    ) -> Iterator[tuple[list[Token], Context]]:
        """Map visible operands to omitted type arguments of ordinary library calls."""
        if not args:
            return
        head = ungroup(args[0])
        if head and head[0].value in {"fun", "λ"}:
            yield from _lambda(head, args[1:], context)
            return
        if (operands := self._declared(args, context)) is not None:
            yield from operands
            return
        name, fixed = _application(args)
        if fixed:
            for arg in args:
                yield arg, Context.FIXED
        else:
            yield from _ordinary(name, args, context)

    def _pieces(self, term: list[Token], context: Context) -> Iterator[tuple[list[Token], Context]]:
        """Separate logical clauses, then comparisons, then arithmetic operands."""
        pairs = matching_pairs(term)
        outer = group_indices(term, pairs, 0, len(term))
        for operators, mode in (
            (_LOGIC, Context.OPEN),
            (_COMPARE, Context.INFER),
            ({"∣"}, None),
            (_OPERANDS, Context.INFER),
        ):
            cuts = [i for i in outer if term[i].value in operators]
            if not cuts:
                continue
            items = list(_split(term, cuts))
            if mode is None:
                yield from _shared(items)
            else:
                for j, item in enumerate(items):
                    yield item, Context.OPEN if j and operators is _COMPARE else mode
            return
        yield from self._other(term, outer, context)

    def _other(
        self, term: list[Token], outer: list[int], context: Context
    ) -> Iterator[tuple[list[Token], Context]]:
        words = [term[i].value for i in outer]
        if "." in words:
            yield term[: outer[words.index(".")]], Context.OPEN
        elif {"|>", "<|", "$"}.intersection(words):
            yield from self._arguments(_pipe(term, outer), context)
        elif term[0].value == "#" and term[1].value == "[":
            yield term[1:], context
        else:
            yield from self._arguments(_spine(term), context)

    def compound(
        self, term: list[Token], context: Context
    ) -> Iterator[tuple[list[Token], Context]]:
        """Handle low-precedence binders before splitting tests inside their bodies."""
        head = term[0].value
        pairs = matching_pairs(term)
        outer = group_indices(term, pairs, 0, len(term))
        if head in LOCAL_BINDINGS | QUANTIFIERS | {"λ", "fun", "show"}:
            yield from _binding(term, outer, context)
        elif head == "if":
            yield from _if_terms(term, outer, context)
        elif head in {"¬", "!"}:
            yield term[1:], Context.OPEN
        elif head == "[" and pairs.get(0) == len(term) - 1:
            yield from _items(term[1:-1], context, True)
        elif any(term[i].value == "," for i in outer):
            yield from _items(term, context, False)
        elif colon := next((i for i in outer if term[i].value == ":"), None):
            yield from _ascribed(term, colon, context)
        else:
            yield from self._pieces(term, context)


def retained_types(
    domain: list[Token], defaults: set[str], resolve: Callable[[str], Declaration] | None = None
) -> set[str]:
    """Inspect only free occurrences of a parameter carrying an initializer."""
    if len(domain) < 2 or len(domain) > 256:
        return set()
    sources = {
        domain[i].start: name
        for i, name in free_references(domain)
        if name in defaults and canonical(domain[i].value) == name
    }
    reader = _Operands(resolve)
    retained: set[str] = set()
    pending = [(domain, Context.OPEN)]
    while pending:
        term, context = pending.pop()
        term = ungroup(term)
        if len(term) == 1:
            if context == Context.INFER and (name := sources.get(term[0].start)):
                retained.add(name)
        elif len(term) > 1:
            pending.extend(reader.compound(term, context))
    return retained

"""Follow inferred arguments in ordinary dependent types without executing Lean.

In `(n : Nat) (k : Nat := n) (ok : k = 7)`, the domain of ok contains
`@Eq (optParam Nat n) k 7`. It depends on n, even if a later call supplies
k explicitly. In `@Eq Nat k 7` the type argument is already fixed. The
distinction matters when supplying only ok and saving the resulting function.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field

from .application_terms import actuals, pipeline, placeholder, read_binders, spine, split_at
from .domain_names import free_references
from .identifiers import canonical
from .model import Token
from .names import Declaration, TypeArguments
from .number_types import NumberTypes
from .syntax import FUN_ARROWS, LOCAL_BINDINGS, QUANTIFIERS
from .type_arguments import Context, project_operands, signature_of
from .type_terms import (
    ARROWS,
    conditional_arms,
    group_indices,
    lambda_arrow,
    let_parts,
    match_results,
    matching_pairs,
    ungroup,
)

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


def _shared(args: list[list[Token]], numbers: NumberTypes) -> Iterator[tuple[list[Token], Context]]:
    context = Context.INFER
    for arg in args:
        yield arg, context
        if not numbers.flexible(arg):
            context = Context.FIXED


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
    yield head, context if bare or [t.value for t in ungroup(typ)] == ["_"] else Context.FIXED


def _if_terms(
    term: list[Token], outer: list[int], context: Context, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    if not (arms := conditional_arms(term, outer)):
        return
    first, last = arms
    start = 3 if first > 3 and term[2].value == ":" else 1
    yield term[start:first], Context.OPEN
    outcomes = [term[first + 1 : last], term[last + 1 :]]
    yield from _choices(outcomes, context, numbers)


def _choices(
    outcomes: list[list[Token]], context: Context, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    if context == Context.FIXED:
        for item in outcomes:
            yield item, context
    else:
        yield from _shared(outcomes, numbers)


def _binding(
    term: list[Token], outer: list[int], context: Context, reader: _Operands
) -> Iterator[tuple[list[Token], Context]]:
    head = term[0].value
    if head in LOCAL_BINDINGS:
        if parsed := let_parts(term):
            name, inputs, typ, value, body = parsed
            if name:
                reader.bind(name, inputs, typ, value, body)
            yield typ, Context.OPEN
            yield value, Context.FIXED if typ else Context.INFER
            yield body, context
    elif head == "show":
        sep = next((i for i in outer if term[i].value == "from"), len(term))
        yield term[1:sep], Context.OPEN
        mode = (
            Context.INFER
            if context != Context.FIXED and placeholder(term[1:sep])
            else Context.FIXED
        )
        yield term[sep + 1 :], mode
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


def _comparison_formals(
    body: list[Token], names: set[str], numbers: NumberTypes
) -> set[str] | None:
    groups = group_indices(body, matching_pairs(body), 0, len(body))
    if any(body[i].value in _LOGIC for i in groups):
        return None
    operator = next((i for i in groups if body[i].value in _COMPARE), None)
    if not operator:
        return None
    left, right = body[:operator], body[operator + 1 :]
    if numbers.flexible(left) and numbers.flexible(right):
        return {name for _, name in free_references(body) if name in names}
    if _formal(left, names) or _formal(right, names):
        return set()
    return None


def _inferred_formals(
    body: list[Token], names: set[str], context: Context, reader: _Operands
) -> set[str]:
    """A type can be fixed within the lambda before the operand is supplied.

    In fun z => z = (7 : Nat) the body fixes z to Nat. With z = 7 or
    7 = z the numeral leaves a shared type to be filled by the caller.
    """
    if not names or reader.level >= 16:
        return set()
    body = ungroup(body)
    if local := _formal(body, names):
        return {local} if context != Context.FIXED else set()
    inner = reader.inside(names)
    if (shared := _comparison_formals(body, names, inner.numbers)) is not None:
        return shared
    return _collect(body, names, inner, context)


@dataclass
class _Function:
    """A locally bound lambda with flexible inputs and a known lexical scope."""

    names: list[str]
    used: set[str]
    open_inputs: set[str]
    fixed_inputs: set[str]
    linked: bool

    def arguments(
        self, args: list[list[Token]], context: Context, numbers: NumberTypes, saved: bool
    ) -> Iterator[tuple[list[Token], Context]]:
        inputs = self.fixed_inputs if context == Context.FIXED else self.open_inputs
        group = Context.INFER
        for name, arg in actuals(self.names, args):
            if name and name not in self.used:
                if saved:
                    yield arg, Context.INFER
            elif name in inputs:
                yield arg, group
                if self.linked and not numbers.flexible(arg):
                    group = Context.FIXED
            else:
                yield arg, Context.FIXED


def _early_uses(body: list[Token]) -> set[str]:
    """Tactics run after inference and cannot supply a lambda's input type."""
    pairs = matching_pairs(body)
    ends = [len(body)]
    deferred = set()
    i = 0
    while i < len(body):
        if i == ends[-1]:
            ends.pop()
        elif i in pairs:
            ends.append(pairs[i])
        elif body[i].value == "by":
            deferred.update(range(i, ends[-1]))
            i = ends[-1]
            continue
        i += 1
    return {key for i, key in free_references(body) if i not in deferred}


def _function(head: list[Token], body: list[Token], reader: _Operands) -> _Function:
    names, fixed = read_binders(head)
    bound = {
        canonical(t.value) for t, after in zip(body, body[1:], strict=False) if after.value == ":"
    }
    usable = set(names) - bound - fixed - {"", "_"}
    return _Function(
        names,
        _early_uses(body) | fixed,
        _inferred_formals(body, usable, Context.OPEN, reader),
        _inferred_formals(body, usable, Context.FIXED, reader),
        not any(t.value in _OPERANDS for t in body),
    )


def _items(
    term: list[Token], context: Context, shared: bool, numbers: NumberTypes
) -> Iterator[tuple[list[Token], Context]]:
    outer = group_indices(term, matching_pairs(term), 0, len(term))
    items = list(split_at(term, [i for i in outer if term[i].value == ","]))
    if shared and context != Context.FIXED:
        yield from _shared(items, numbers)
    else:
        for item in items:
            yield item, Context.FIXED if context == Context.FIXED else Context.INFER


@dataclass
class _Operands:
    resolve: Callable[[str], Declaration] | None
    locals: dict[int, TypeArguments | _Function | None] = field(default_factory=dict)
    functions: dict[int, _Function] = field(default_factory=dict)
    formals: frozenset[str] = frozenset()
    numbers: NumberTypes = field(init=False)
    level: int = 0

    def __post_init__(self) -> None:
        self.numbers = NumberTypes(self.resolve, formals=self.formals)

    def inside(self, names: set[str]) -> _Operands:
        nested = _Operands(
            self.resolve, self.locals, self.functions, frozenset(names), self.level + 1
        )
        nested.numbers.bindings = self.numbers.bindings
        return nested

    def _function(self, head: list[Token], body: list[Token]) -> _Function:
        # In nested lets, each initializer may occur in several analyses of its parent.
        position = head[0].start
        if position not in self.functions:
            self.functions[position] = _function(head, body, self)
        return self.functions[position]

    def _lookup(self, token: Token) -> TypeArguments | _Function | None:
        if token.start in self.locals:
            return self.locals[token.start]
        if token.kind != "ident":
            return None
        name = canonical(token.value)
        return signature_of(name, self.resolve(name) if self.resolve else None)

    def _helper(self, inputs: list[Token], value: list[Token]) -> TypeArguments | _Function | None:
        if inputs:
            return self._function(inputs, value)
        term = ungroup(value)
        if term and term[0].value in {"fun", "λ"} and (arrow := lambda_arrow(term)) and arrow > 1:
            return self._function(term[1:arrow], term[arrow + 1 :])
        if len(term) == 2 and term[0].value == "@":
            term = term[1:]
        return self._lookup(term[0]) if len(term) == 1 else None

    def bind(
        self,
        name: str,
        inputs: list[Token],
        typ: list[Token],
        value: list[Token],
        body: list[Token],
    ) -> None:
        """Map only free uses in this body. A later binding cannot change the alias."""
        target = None if typ else self._helper(inputs, value)
        result = self.numbers.define(inputs, typ, value)
        for i, ref in free_references(body):
            if ref == name and canonical(body[i].value) == name:
                self.locals[body[i].start] = target
                self.numbers.bindings[body[i].start] = result

    def _arguments(
        self, args: list[list[Token]], context: Context
    ) -> Iterator[tuple[list[Token], Context]]:
        """Use the binder order of the callee for both named and positional inputs."""
        if not args:
            return
        head = ungroup(args[0])
        if head and head[0].value in {"fun", "λ"}:
            if (arrow := lambda_arrow(head)) and arrow > 1:
                body = head[arrow + 1 :]
                yield body, context
                function = self._function(head[1:arrow], body)
                yield from function.arguments(args[1:], context, self.numbers, False)
            return
        explicit = args[0][0].value == "@"
        if explicit:
            args = args[1:]
        if not args:
            return
        signature = self._lookup(args[0][0])
        if isinstance(signature, _Function):
            yield from signature.arguments(args[1:], context, self.numbers, True)
        elif signature:
            yield from project_operands(
                signature, args[1:], context, explicit, self.formals, self.numbers.flexible
            )
        else:
            for arg in args[1:]:
                yield arg, Context.FIXED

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
            items = list(split_at(term, cuts))
            if mode is None:
                yield from _shared(items, self.numbers)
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
            yield from self._arguments(pipeline(term, outer), context)
        elif term[0].value == "#" and term[1].value == "[":
            yield term[1:], context
        else:
            yield from self._arguments(spine(term), context)

    def compound(
        self, term: list[Token], context: Context
    ) -> Iterator[tuple[list[Token], Context]]:
        """Handle low-precedence binders before splitting tests inside their bodies."""
        head = term[0].value
        pairs = matching_pairs(term)
        outer = group_indices(term, pairs, 0, len(term))
        if head in LOCAL_BINDINGS | QUANTIFIERS | {"λ", "fun", "show"}:
            yield from _binding(term, outer, context, self)
        elif head == "if":
            yield from _if_terms(term, outer, context, self.numbers)
        elif head == "match":
            yield from _choices(match_results(term), context, self.numbers)
        elif head in {"¬", "!"}:
            yield term[1:], Context.OPEN
        elif head == "[" and pairs.get(0) == len(term) - 1:
            yield from _items(term[1:-1], context, True, self.numbers)
        elif any(term[i].value == "," for i in outer):
            yield from _items(term, context, False, self.numbers)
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
    return _collect(domain, defaults, _Operands(resolve), Context.OPEN)


def _collect(
    domain: list[Token], defaults: set[str], reader: _Operands, initial: Context
) -> set[str]:
    sources = {
        domain[i].start: name
        for i, name in free_references(domain)
        if name in defaults and canonical(domain[i].value) == name
    }
    retained: set[str] = set()
    pending = [(domain, initial)]
    while pending:
        term, context = pending.pop()
        term = ungroup(term)
        if len(term) == 1:
            if context == Context.INFER and (name := sources.get(term[0].start)):
                retained.add(name)
        elif len(term) > 1:
            pending.extend(reader.compound(term, context))
    return retained

"""Recognize complete local syntax with literal punctuation and atomic arguments."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from copy import copy
from dataclasses import replace
from itertools import islice
from typing import NamedTuple

from .identifiers import canonical, parent_name
from .lexer import lex
from .model import Source, Token, Unit
from .names import Declaration, OpenNames
from .notation_forms import (
    MAX_FORMS,
    PUNCTUATION,
    Form,
    Pattern,
    atomic_argument,
    binder_operators,
    collection_syntax,
    covered_operators,
    literal_marker,
    product_override,
)
from .precedence import LEVELS, Binding, Operator, Product, binding, classify_chain, level, spells
from .syntax import EXISTENTIALS, QUANTIFIERS, Command, Scope
from .type_terms import existential, group_indices, matching_pairs

LAYOUT_SYMBOLS = QUANTIFIERS | {":"}
ATOMS = {"num", "ident", "str", "char"}
SCALAR_TYPES = {"ℝ≥0": "NNReal.", "ℝ≥0∞": "ENNReal.", "ℚ≥0": "NNRat."}


def _scalar(tokens: list[Token], i: int, active: Callable[[str], bool]) -> tuple[Token, int] | None:
    """Mathlib's nonnegative scalar symbols are atomic only in their notation scopes."""
    if tokens[i].value not in {"ℝ", "ℚ"}:
        return None
    for length in (4, 3):
        part = tokens[i : i + length]
        value = "".join(t.value for t in part)
        if value not in SCALAR_TYPES or not active(SCALAR_TYPES[value]):
            continue
        if all(a.end == b.start for a, b in zip(part, part[1:], strict=False)):
            return replace(part[0], value=value, end=part[-1].end, kind="ident"), len(part)
    return None


def scalar_types(tokens: list[Token], active: Callable[[str], bool]) -> list[Token]:
    """Retain a spaced comparison and every other operand of the original type."""
    if not any(t.value == "≥" for t in tokens):
        return tokens
    result = []
    i = 0
    while i < len(tokens):
        if match := _scalar(tokens, i, active):
            symbol, width = match
            result.append(symbol)
            i += width
        else:
            result.append(tokens[i])
            i += 1
    return result


def _form(tokens: list[Token]) -> list[str] | None:
    # Deliberately exclude repetitions, parser combinators, precedence and
    # arbitrary terms. Only finite forms with unambiguous token widths qualify.
    if not 5 <= len(tokens) <= 20 or [t.value for t in tokens[-2:]] != [":", "term"]:
        return None
    parts = []
    for t in tokens[2:-2]:
        if t.value in ATOMS:
            parts.append(t.value)
        elif (symbol := literal_marker(t)) in PUNCTUATION:
            parts.append(symbol)
        else:
            return None
    return parts if PUNCTUATION.intersection(parts) else None


def _accepts(part: str, t: Token) -> bool:
    if part == "num":
        return t.kind == "number" and (
            "." not in t.value and (t.value.startswith("0x") or "e" not in t.value.lower())
        )
    if part == "ident":
        return t.kind == "ident"
    if part == "str":
        return t.value.startswith('literal:"')
    if part == "char":
        return t.value.startswith("literal:'")
    return part == t.value


class Notation:
    """File-local declarations affect later commands only. Overloads stay conservative."""

    def __init__(self):
        self.forms: dict[str, list[str] | None] = {}

    def register(self, unit: Unit) -> None:
        tokens = unit.tokens
        if len(tokens) < 2 or tokens[0].value != "syntax":
            return
        head = literal_marker(tokens[1])
        if not head.endswith("%") or not head[:-1].isidentifier():
            return
        key = head[:-1]
        self.forms[key] = None if key in self.forms else _form(tokens)

    def _end(self, tokens: list[Token], i: int) -> int:
        parts = self.forms.get(tokens[i].value)
        if not parts or i + 2 + len(parts) > len(tokens):
            return i
        if tokens[i + 1].value != "%" or tokens[i].end != tokens[i + 1].start:
            return i
        if all(_accepts(part, tokens[j]) for j, part in enumerate(parts, start=i + 2)):
            return i + 2 + len(parts)
        return i

    def ordinary(self, tokens: list[Token]) -> Iterator[Token]:
        """Omit complete grammar atoms from delimiter checks only. All other rules see them."""
        if not self.forms:
            yield from tokens
            return
        i = 0
        while i < len(tokens):
            end = self._end(tokens, i)
            if end == i:
                yield tokens[i]
                i += 1
            else:
                i = end


# A slot must cover a non-empty term. Fixed tokens come from the declaration,
# never from an untrusted parser or macro expansion.
Resolve = Callable[[str, int], Declaration]
OPERATORS = {"infix", "infixl", "infixr", "notation", "prefix", "postfix"}
TERM_SYNTAX = {"syntax", "macro", "elab", "notation"}


class Shape(NamedTuple):
    pattern: Pattern
    names: list[str]
    operands: list[int | None]
    precedence: int | None
    joints: frozenset[int]

    def with_operands(self, kind: str) -> tuple[Pattern, frozenset[int]]:
        """Expand mixfix shorthand, retaining adjacent parts of each literal."""
        if kind == "notation":
            return self.pattern, self.joints
        if kind == "prefix":
            return (*self.pattern, None), self.joints
        parts = (None, *self.pattern)
        if kind != "postfix":
            parts = (*parts, None)
        return parts, frozenset(i + 1 for i in self.joints)


def _items(tokens: list[Token]) -> Iterator[tuple[Token, int | None]]:
    """A notation hole can carry a parser precedence, as in e:51 or e:max."""
    pairs = matching_pairs(tokens)
    i = 0
    while i < len(tokens):
        t = tokens[i]
        i += 1
        precedence = 0
        if t.kind == "ident" and i + 1 < len(tokens) and tokens[i].value == ":":
            end = pairs.get(i + 1, i + 1) + 1
            precedence = level(tokens[i + 1 : end])
            i = end
        yield t, precedence


def _parts(tokens: list[Token], precedence: int | None) -> Shape | None:
    parts: list[str | None] = []
    names = []
    operands = []
    joints: set[int] = set()
    for t, limit in _items(tokens):
        if t.kind == "ident":
            names.append(t.value)
            operands.append(limit)
            parts.append(None)
        elif (symbol := literal_marker(t)) and len(symbol) <= 32:
            fragment = lex(Source("", symbol))
            if fragment.errors or fragment.comments or not fragment.tokens:
                return None
            joints.update(range(len(parts) + 1, len(parts) + len(fragment.tokens)))
            parts.extend(item.value for item in fragment.tokens)
        else:
            return None
    if not parts or len(parts) > 24:
        return None
    return Shape(tuple(parts), names, operands, precedence, frozenset(joints))


def _pattern(lhs: list[Token]) -> Shape | None:
    i = 0
    precedence = LEVELS["lead"]
    pairs = matching_pairs(lhs)
    if len(lhs) > 2 and lhs[0].value == ":":
        i = pairs.get(1, 1) + 1
        precedence = level(lhs[1:i])
    while i in pairs and lhs[i].value == "(" and lhs[i + 1].value in {"priority", "name"}:
        i = pairs[i] + 1
    items = lhs[i:]
    if (
        lhs
        and lhs[0].value != ":"
        and items
        and literal_marker(items[0])
        and literal_marker(items[-1])
    ):
        precedence = LEVELS["max"]
    return _parts(items, precedence)


def _arguments(args: list[Token], names: list[str]) -> bool:
    if any(t.kind not in {"ident", "number"} for t in args):
        return False
    return sorted(t.value for t in args if t.value in names) == sorted(names)


def _direct(rhs: list[Token], names: list[str], extra: int, known: Resolve) -> bool | Product:
    """Each slot occurs once, optionally alongside fixed names or numbers."""
    if not rhs or rhs[0].kind != "ident" or rhs[0].value in names:
        return False
    if not _arguments(rhs[1:], names):
        return False
    supplied = len(rhs) - 1 + extra
    decl = known(canonical(rhs[0].value), supplied)
    if decl.polymorphic_product and supplied == len(names) + extra == 2:
        return Product()
    return decl.predicate and (decl.arity is None or decl.arity.accepts(supplied))


def _expansion(kind: str, lhs: list[Token], rhs: list[Token], known: Resolve) -> Form | None:
    shape = _pattern(lhs)
    if shape is None or (kind != "notation" and shape.names):
        return None
    parts, joints = shape.with_operands(kind)
    predicate = _direct(rhs, shape.names, parts.count(None) - len(shape.names), known)
    left, right = parts[0] is None, parts[-1] is None
    limits = binding(kind, shape.precedence, shape.operands, left, right)
    # A single declared atom may consist of several lexical tokens. More
    # complex forms need their whole sequence of delimiters to match.
    symbol = ()
    if parts.count(None) == left + right and sum(bool(literal_marker(t)) for t in lhs) == 1:
        symbol = tuple(word for word in parts if word is not None)
    return Form(parts, Operator(symbol, limits, predicate), joints)


class Judgments:
    """Recognize direct applications in visible definitions of notation."""

    def __init__(self):
        self.forms: dict[str, dict[int, Form]] = {}
        self.locals: dict[int, list[tuple[str, int]]] = {}
        self.scoped: dict[str, dict[str, list[Form]]] = {}
        self.active: set[str] = set()
        self.exported: list[tuple[str, Form]] = []
        self.numeric_derivation: bool | None = None
        self.alternatives: dict[str, int] = {}

    def include(self, namespace: str, form: Form) -> None:
        marker = form.marker()
        if namespace:
            self.scoped.setdefault(marker, {}).setdefault(namespace, []).append(form)
        else:
            # Negative keys cannot collide with local source offsets.
            group = self.forms.setdefault(marker, {})
            group[-len(group) - 1] = form

    def exclusive(self, marker: str, namespace: str, count: int = 1) -> bool:
        """A library-specific interpretation requires the exact, unshadowed forms."""
        group = self.scoped.get(marker, {})
        return (
            namespace in self.active
            and len(group.get(namespace, ())) == count
            and len(self._candidates([marker])) == count
        )

    def _close(self, depth: int) -> None:
        self.alternatives = {k: d for k, d in self.alternatives.items() if d <= depth}
        for previous in tuple(self.locals):
            if previous <= depth:
                continue
            for marker, offset in self.locals.pop(previous):
                del self.forms[marker][offset]
                if not self.forms[marker]:
                    del self.forms[marker]

    def update(self, cmd: Command, scope: Scope, opened: OpenNames, known: Resolve) -> None:
        depth = len(scope.stack)
        if cmd.kind == "end":
            self._close(depth)
        if cmd.kind in OPERATORS | TERM_SYNTAX:
            self._register(cmd, scope, known)
        if self.scoped:
            self.active = opened.scopes()
            namespace = canonical(scope.namespace.removesuffix("."))
            while namespace:
                self.active.add(namespace + ".")
                namespace = parent_name(namespace)

    def _register(self, cmd: Command, scope: Scope, known: Resolve) -> None:
        if cmd.kind in TERM_SYNTAX and (literal := collection_syntax(cmd)):
            self._publish(cmd, scope, literal)
        if cmd.kind not in OPERATORS or len(cmd.tokens) > 64:
            return
        rest = cmd.rest
        split = next((i for i, t in enumerate(rest) if t.value == "=>"), None)
        if split is None:
            return
        form = _expansion(cmd.kind, rest[:split], rest[split + 1 :], known)
        if form is not None:
            self._publish(cmd, scope, form)

    def _publish(self, cmd: Command, scope: Scope, form: Form) -> None:
        if not (marker := form.marker()):
            return
        namespace = canonical(scope.namespace) if "scoped" in cmd.modifiers else ""
        if (scope.public or "public" in cmd.modifiers) and not cmd.modifiers & {"local", "private"}:
            self.exported.append((namespace, form))
        if namespace:
            self.include(namespace, form)
            return
        self.forms.setdefault(marker, {})[cmd.keyword.start] = form
        if "local" in cmd.modifiers:
            self.locals.setdefault(len(scope.stack), []).append((marker, cmd.keyword.start))

    def _visible(self, tail: list[str]) -> Iterator[Form]:
        for marker in set(tail):
            if marker in self.forms:
                yield from self.forms[marker].values()
            if names := self.scoped.get(marker):
                for namespace in self.active:
                    yield from names.get(namespace, ())

    def inside(self, opened: OpenNames) -> Judgments:
        """Share the declarations but give this term its own active syntax."""
        if not self.scoped:
            return self
        child = copy(self)
        child.active = self.active | opened.scopes()
        return child

    def joint_end(self, tokens: list[Token], i: int) -> int:
        """End of the longest visible contiguous operator starting at i."""
        word = tokens[i].value
        if word not in self.forms and word not in self.scoped:
            return i
        stop = i
        for form in self._candidates([word]):
            atom = form.operator.symbol
            if len(atom) > 1 and spells(tokens, i, atom):
                stop = max(stop, i + len(atom))
        return stop

    def mark_punctuation(self, tokens: list[Token]) -> None:
        """Retain exact locations without treating an operator as a binder or type annotation."""
        if not self.forms and not self.scoped:
            return
        stop = 0
        for i, token in enumerate(tokens):
            if i >= stop:
                stop = self.joint_end(tokens, i)
            if i < stop and token.value in LAYOUT_SYMBOLS:
                tokens[i] = replace(token, operator_part=True)

    def binder_operators(self, tokens: list[Token]) -> frozenset[int] | None:
        """Check visible lexical atoms before an existential can consume the rest of a type."""
        if not (EXISTENTIALS.intersection(self.forms) or EXISTENTIALS.intersection(self.scoped)):
            return frozenset()
        forms = {name: self._candidates([name]) for name in EXISTENTIALS}
        return binder_operators(tokens, forms)

    def _candidates(self, words: list[str]) -> list[Form]:
        # One extra entry distinguishes an exact fit from a truncated lookup.
        return list(islice(self._visible(words), MAX_FORMS + 1))

    def defines(self, symbol: str) -> bool:
        if symbol in {"×", "×'"}:
            return product_override(self._candidates(["×"]), symbol)
        return bool(self._candidates([symbol]))

    def argument(self, tokens: list[Token]) -> bool:
        """Only a complete leading form can occupy this argument slot."""
        forms = self._candidates([tokens[0].value])
        return len(forms) <= MAX_FORMS and sum(atomic_argument(f, tokens) for f in forms) == 1

    def _tight_prefix(self, word: str) -> bool:
        forms = list(islice(self._visible([word]), 2))
        if len(forms) != 1:
            return False
        op = forms[0].operator
        return op.symbol == (word,) and op.binding == Binding(LEVELS["max"], None, LEVELS["max"])

    def product_domains(self, tokens: list[Token]) -> list[list[Token]]:
        """A prefix at max and its operand occupy one ordinary argument slot."""
        result = []
        pending: list[Token] = []
        for group in Product.direct(tokens):
            pending.extend(group)
            if len(group) == 1 and self._tight_prefix(group[0].value):
                continue
            result.append(pending)
            pending = []
        return [] if pending else result

    def classify(
        self, tokens: list[Token], tail: list[str], relations: set[str]
    ) -> bool | Product | None:
        if len(tail) == 1 and tail[0] in EXISTENTIALS:
            return existential(tokens)
        compound = "×" in tail or "⊕" in tail
        if not self.forms and not self.scoped and not compound:
            return None
        # The marker must be at top level. Only inspect a bounded number
        # of candidate grammars, even for many declarations of one symbol.
        visible = self._candidates(tail)
        if not visible and not compound:
            return None
        if len(visible) > MAX_FORMS:
            return False
        return _classify(tokens, len(tail), visible, relations)


def _classify(
    tokens: list[Token], outer_count: int, visible: list[Form], relations: set[str]
) -> bool | Product | None:
    pairs = matching_pairs(tokens)
    operators = [f.operator for f in visible if f.operator.symbol]
    top = group_indices(tokens, pairs, 0, len(tokens))[:outer_count]
    last = top[-1]
    if tokens[last].value in EXISTENTIALS and last + 1 < len(tokens):
        # The type walker ended at this builtin binder. Its entire body is
        # a single operand for the outer expression, like a grouped term.
        operand = replace(tokens[last], value="", end=tokens[-1].end, kind="group")
        tokens = [*tokens[:last], operand]
    covered = covered_operators(visible, tokens, pairs, top)
    if covered is None:
        return False
    return classify_chain([tokens[i] for i in top], operators, relations, covered)

"""Resolve a term-local namespace before classifying a complete result."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Self

from .application_terms import application
from .identifiers import canonical, parent_name
from .model import Token
from .names import Exports
from .notation import Judgments, literal_marker
from .resolution import Resolution
from .syntax import META, Command, Scope
from .type_terms import group_span, matching_pairs

ARITHMETIC_CLASSES = {"+": "HAdd", "-": "HSub", "*": "HMul", "/": "HDiv", "%": "HMod", "^": "HPow"}
ARITHMETIC = frozenset(ARITHMETIC_CLASSES)
_OPERATORS = ARITHMETIC | {"++", "::", "|>", "<|>", "<$>", ">>=", "[", "×", "×'", "⊕"}
_OPERATOR_CLASSES = frozenset(ARITHMETIC_CLASSES.values()) | {
    "HAppend",
    "OfNat",
    "OrElse",
    "Alternative",
    "Functor",
    "Applicative",
    "Bind",
    "Monad",
    "GetElem",
    "GetElem?",
}
APPEND_ARITIES = {"BitVec": 1, "Vector": 2, "Array": 1, "List": 1, "String": 0}


def _same_append_type(cmd: Command) -> bool:
    """An instance can change the length without changing the method namespace."""
    typ, _ = cmd.signature()
    head = application(typ)
    if not head or head.name.removeprefix("_root_.") != "HAppend" or len(head.args) != 3:
        return False
    names = set()
    for arg in head.args:
        if not (part := application(arg)) or part.explicit:
            return False
        if APPEND_ARITIES.get(part.name.removeprefix("_root_.")) != len(part.args):
            return False
        if any(slot[0].kind != "ident" and slot[0].value != "(" for slot in part.args):
            return False
        names.add(part.name)
    return len(names) == 1


def standard_bool(cmd: Command, name: str, body: int) -> bool:
    """Do not let the definition of Bool itself suppress the built-in coercion."""
    if name != "Bool" or cmd.kind != "inductive":
        return False
    constructors = ["|", "false", ":", "Bool", "|", "true", ":", "Bool"]
    return [t.value for t in cmd.tokens[body:]] == constructors


def _operators(cmd: Command) -> set[str]:
    """Check grammar markers and quoted patterns, excluding expansion bodies."""
    result: set[str] = set()
    rules = cmd.kind in {"macro_rules", "elab_rules"}
    tokens = cmd.rest
    for i, t in enumerate(tokens):
        if rules:
            if t.value.startswith("template:") and i and tokens[i - 1].value == "|":
                result.update(_OPERATORS.intersection(t.value.split()))
        elif t.value == "=>":
            break
        elif (marker := literal_marker(t)) in _OPERATORS:
            result.add(marker)
    return result


def open_separator(
    tokens: list[Token], pairs: dict[int, int], start: int, stop: int
) -> tuple[int | None, int]:
    """Return the end of the header and the amount scanned, even on malformed input."""
    i = start + 1
    while i < stop:
        token = tokens[i]
        if token.value == "in":
            return (i if i > start + 1 else None), i - start
        if token.kind != "ident" and token.value not in {"(", ",", "→", "->"}:
            break
        i = pairs.get(i, i) + 1
    return None, i - start


def _open_prefix(
    tokens: list[Token], pairs: dict[int, int], first: int, end: int
) -> tuple[int, int, int] | None:
    start, stop = group_span(tokens, pairs, first, end)
    if start >= stop or tokens[start].value != "open":
        return None
    split, _ = open_separator(tokens, pairs, start, min(stop, 512))
    if split is None or split + 1 >= stop:
        return None
    return start, split, stop


@dataclass
class OpenScope(Resolution):
    """An expression can make names and syntax visible together."""

    notation: Judgments = field(default_factory=Judgments)

    def bool_visible(self, binders: Exports | None = None) -> bool:
        if binders and "Bool" in binders:
            return False
        return self._resolve("Bool").builtin_bool

    def _standard_relation(self, tail: list[str]) -> bool:
        """Recognize standard order and assertion notation only in their scopes."""
        if "⊑" in tail:
            return self._scope_active("Lean.Order.")
        if "⊢" not in tail or not self._scope_active("Std.Do."):
            return False
        return any(a == "⊢" and b == "ₛ" for a, b in zip(tail, tail[1:], strict=False))

    def _scope_active(self, prefix: str) -> bool:
        return canonical(self.namespace).startswith(prefix) or prefix in self.opened.scopes()

    def note_alternative(self, target: str, depth: int) -> None:
        blocked = self.notation.alternatives
        blocked[target] = min(depth, blocked.get(target, depth))

    def competing(self, target: str) -> bool:
        mask = self.imported.public if self.exporting else self.imported.internal
        return target in self.notation.alternatives or bool(
            self.index.alternatives.get(target, 0) & mask
        )

    def _record_operator_instance(self, cmd: Command, scope: Scope) -> None:
        # Replacing the operation's result type does not change the fact
        # that both inputs are data. Track this separately from syntax.
        classes = {t.value.removeprefix("_root_.") for t in cmd.rest if t.kind == "ident"}
        if "HAppend" in classes and _same_append_type(cmd):
            classes.discard("HAppend")
        for target in classes.intersection(_OPERATOR_CLASSES):
            key = "instance " + target
            self.note_alternative(key, len(scope.stack) if "local" in cmd.modifiers else 0)
            if not cmd.modifiers & {"local", "private"}:
                self.names.alternatives.add(key)

    def record_operators(self, cmd: Command, scope: Scope) -> None:
        """An operator can be redefined even by syntax we cannot expand."""
        if cmd.kind == "instance":
            self._record_operator_instance(cmd, scope)
            return
        if cmd.kind not in META or cmd.kind == "unif_hint":
            return
        depth = len(scope.stack) if "local" in cmd.modifiers else 0
        # Even with `module` and no `public section`, non-local
        # grammar is visible to importers.
        public = not cmd.modifiers & {"local", "private"}
        namespace = canonical(scope.namespace) if "scoped" in cmd.modifiers else ""
        for marker in _operators(cmd):
            # A leading marker identifies an override. Track scoped
            # providers separately so closing a namespace restores meaning.
            keys = (marker + namespace, "scoped " + marker) if namespace else (marker,)
            for key in keys:
                self.note_alternative(key, depth)
                if public:
                    self.names.alternatives.add(key)

    def operator_override(self, marker: str) -> bool:
        if self.competing(marker) or self.notation.defines(marker):
            return True
        if not self.competing("scoped " + marker):
            return False
        scope = canonical(self.namespace.removesuffix("."))
        while scope:
            if self.competing(marker + scope + "."):
                return True
            scope = parent_name(scope)
        return any(self.competing(marker + ns) for ns in self.opened.scopes())

    def inside_open(self, header: list[Token]) -> Self:
        opened = self.opened.inside(header, self.open_targets)
        return replace(self, opened=opened, notation=self.notation.inside(opened))

    def opened_value(self, tokens: list[Token]) -> tuple[Self, list[Token]]:
        """Strip whole open prefixes, including nested and parenthesized opens."""
        if not tokens or tokens[0].value not in {"open", "("}:
            return self, tokens
        if not any(t.value == "open" for t in tokens[:32]):
            return self, tokens
        pairs = matching_pairs(tokens)
        first, end = 0, len(tokens)
        scope = self
        while first < 512 and (op := _open_prefix(tokens, pairs, first, end)):
            start, split, end = op
            scope = scope.inside_open(tokens[start + 1 : split])
            first = split + 1
        if not first:
            return self, tokens
        result = tokens[first:end]
        if scope.notation is not self.notation:
            scope.notation.mark_punctuation(result)
        return scope, result

"""Advisory source checks for explicitly annotated, single-literal programs."""

from __future__ import annotations

from dataclasses import dataclass, field

from .evidence import Emitter
from .lexer import BOOL_LITERALS
from .model import Token, Unit
from .prop_types import matching_pairs, typed_binders, value_range
from .syntax import Command, Scope, outer_indices

INTEGER = frozenset(
    [
        "Int",
        "UInt8",
        "UInt16",
        "UInt32",
        "UInt64",
        "USize",
        "Int8",
        "Int16",
        "Int32",
        "Int64",
        "ISize",
    ]
)
FRACTIONAL = frozenset({"Float", "Float32", "Rat"})
ACCEPTS = {
    "Bool": {"Bool"},
    "String": {"String"},
    "Char": {"Char"},
    "Unit": {"Unit"},
    "numeral": INTEGER | FRACTIONAL | {"Nat"},
    "negative numeral": INTEGER | FRACTIONAL,
    "decimal": FRACTIONAL,
}
TYPES = frozenset().union(*ACCEPTS.values())
EXAMPLES = {
    "String": 'a quoted string such as "ready"',
    "Char": "a single character such as 'x'",
    "Bool": "true or false",
    "Unit": "()",
    "Nat": "a nonnegative whole number such as 2",
}
NUMERIC_INSTANCES = {
    "OfNat": ("numeral", "negative numeral"),
    "OfScientific": ("decimal",),
    "Neg": ("negative numeral",),
}
CONVERSIONS = {"Coe", "CoeHead", "CoeTail", "CoeOut", "CoeDep", "CoeT"} | NUMERIC_INSTANCES.keys()


def _unwrapped(tokens: list[Token]) -> list[Token]:
    # Only one or two inner tokens can match. Preserve the unit constructor ().
    left, right = 0, len(tokens)
    while right - left > 2 and tokens[left].value == "(" and tokens[right - 1].value == ")":
        left += 1
        right -= 1
    return tokens[left:right]


def _number_kind(token: Token, negative: bool = False) -> str:
    raw = token.value
    if "." in raw or not raw.startswith(("0x", "0X")) and ("e" in raw or "E" in raw):
        return "decimal"
    return "negative numeral" if negative else "numeral"


def _two_token_kind(first: Token, second: Token) -> str | None:
    if first.value == "(" and second.value == ")":
        return "Unit"
    if first.value == "-" and second.kind == "number":
        return _number_kind(second, negative=True)
    return None


def _kind(body: list[Token]) -> str | None:
    if len(body) == 2:
        return _two_token_kind(*body)
    if len(body) != 1:
        return None
    t = body[0]
    if t.value.removeprefix("_root_.") in BOOL_LITERALS:
        return "Bool"
    if t.kind == "number":
        return _number_kind(t)
    if t.value.startswith(('literal:"', "literal:r")):
        return "String"
    if t.value.startswith("literal:'"):
        return "Char"
    return None


def _instances(tokens: list[Token]) -> set[str]:
    """Summarize visible conversion directions without retaining literal payloads."""
    result = set()
    for i, t in enumerate(tokens):
        name = t.value.removeprefix("_root_.")
        if name not in CONVERSIONS or i + 1 >= len(tokens):
            continue
        first = tokens[i + 1].value.removeprefix("_root_.")
        if first not in TYPES:
            continue
        if name.startswith("Coe"):
            rest = [
                a.value.removeprefix("_root_.")
                for a in tokens[i + 2 : i + 5 if name == "CoeDep" else i + 3]
            ]
            result.update(f"{first} to {target}" for target in rest if target in TYPES)
        else:
            result.update(f"{kind} to {first}" for kind in NUMERIC_INSTANCES[name])
    return result


def _rebindings(tokens: list[Token]) -> set[str]:
    names = {name for name, _ in typed_binders(tokens) if name in TYPES or name in BOOL_LITERALS}
    for i, t in enumerate(tokens):
        if t.value == ":=" and i and tokens[i - 1].value in BOOL_LITERALS:
            names.add(tokens[i - 1].value)
    return names | _instances(tokens)


@dataclass
class LiteralScope:
    """Share small immutable snapshots. A later variable must not hide earlier warnings."""

    sections: dict[int, set[str]] = field(default_factory=dict)
    aliases: dict[str, set[str]] = field(default_factory=dict)
    scoped: dict[str, set[str]] = field(default_factory=dict)
    named: dict[str, set[str]] = field(default_factory=dict)
    visible: frozenset[str] = frozenset()

    def _refresh(self, namespace: str) -> None:
        active: set[str] = set()
        for names in self.sections.values():
            active.update(names)
        for prefix in ("", *(namespace[: i + 1] for i, c in enumerate(namespace) if c == ".")):
            active.update(self.aliases.get(prefix, ()))
            active.update(self.scoped.get(prefix, ()))
        self.visible = frozenset(active)

    def _open(self, cmd: Command, depth: int) -> None:
        words = [t.value for t in cmd.rest]
        if not words or "in" in words:
            return
        for name in words:
            if name == "scoped":
                continue
            prefix = name + "."
            if prefix in self.scoped:
                self.sections.setdefault(depth, set()).update(self.scoped[prefix])
            if words[0] != "scoped" and prefix in self.aliases:
                self.sections.setdefault(depth, set()).update(self.aliases[prefix])

    def _activate(self, names: set[str], modifiers: set[str], scope: Scope) -> None:
        if "scoped" in modifiers:
            self.scoped.setdefault(scope.namespace, set()).update(names)
        else:
            depth = len(scope.stack) if "local" in modifiers else 0
            self.sections.setdefault(depth, set()).update(names)

    def _attribute(self, cmd: Command, scope: Scope) -> None:
        words = [t.value for t in cmd.rest]
        if "]" not in words:
            return
        end = words.index("]")
        flags = set(words[:end])
        if "instance" not in flags or "-" in flags:
            return
        for name in words[end + 1 :]:
            if names := self.named.get(scope.namespace + name) or self.named.get(name):
                self._activate(names, flags, scope)

    def directive(self, cmd: Command, scope: Scope) -> None:
        depth = len(scope.stack)
        if cmd.kind in {"variable", "variable?"}:
            names = _rebindings(cmd.rest)
            if names:
                self.sections.setdefault(depth, set()).update(names)
        elif cmd.kind == "attribute":
            self._attribute(cmd, scope)
        elif cmd.kind == "open":
            self._open(cmd, depth)
        elif cmd.kind == "end":
            self.sections = {i: s for i, s in self.sections.items() if i <= depth}
        if self.sections or self.aliases or self.scoped or self.visible:
            self._refresh(scope.namespace)

    def record(self, unit: Unit, cmd: Command, scope: Scope) -> None:
        prefix, dot, name = unit.name.rpartition(".")
        if name in TYPES or name in BOOL_LITERALS:
            self.aliases.setdefault(prefix + dot, set()).add(name)
            self._refresh(scope.namespace)
        if unit.signature and (names := _instances(unit.header)):
            self.named[unit.name] = names
            if unit.kind == "instance" or "instance" in cmd.modifiers:
                self._activate(names, cmd.modifiers, scope)
                self._refresh(scope.namespace)
        unit.literal_overrides = self.visible


def _value(unit: Unit, target: str) -> list[Token]:
    body = unit.body
    if len(body) > 2 and body[0].value in {"(", "by"}:
        first, end = value_range(body, matching_pairs(body), 0, len(body), {target})
        body = body[first:end]
    # Erasure can leave empty parentheses. They are not a unit value.
    if len(body) == 2 and any(body[0].end <= a < body[1].start for a, _ in unit.excluded):
        return []
    return body


def _annotation(unit: Unit) -> tuple[str, int] | None:
    header = unit.header
    if not unit.signature or not header or header[-1].value != ":=":
        return None
    colon = next((i for i in outer_indices(header) if header[i].value == ":"), None)
    if colon is None:
        return None
    result = _unwrapped(header[colon + 1 : -1])
    if len(result) != 1 or result[0].value.removeprefix("_root_.") not in TYPES:
        return None
    return result[0].value, colon


def _mismatch(unit: Unit) -> tuple[list[Token], str, str] | None:
    annotation = _annotation(unit)
    if not annotation:
        return None
    spelling, colon = annotation
    target = spelling.removeprefix("_root_.")
    body = _value(unit, target)
    kind = _kind(body)
    if not kind or target in ACCEPTS[kind]:
        return None
    shadowed = unit.literal_overrides | _rebindings(unit.tokens[:colon])
    if {spelling, body[0].value, f"{kind} to {target}"}.intersection(shadowed):
        return None
    return body, target, kind


def _location(out: Emitter, body: list[Token]) -> Token:
    first, last = body[0], body[-1]
    if first is last or first.line != last.line:
        return first
    src = out.program.source
    # Preserve a comment between tokens when a reader replaces the selection.
    if src.text[first.end : last.start].strip():
        return first
    return src.token(first.start, last.end)


def check_literals(out: Emitter) -> None:
    """Use Lean's own diagnostic when an actual elaboration is available."""
    if out.program.semantic.version or "COR010" in out.policy.ignore:
        return
    for unit in out.program.units:
        if unit.kind not in {"def", "abbrev", "opaque", "example"}:
            continue
        if conflict := _mismatch(unit):
            body, target, kind = conflict
            example = EXAMPLES.get(target, "a number such as 2")
            value = kind if kind[0].islower() else f"{kind} value"
            out.add(
                "COR010",
                _location(out, body),
                f"The declared result is {target}. The body looks like a {value}. "
                f"For {target}, try {example}.",
                unit,
                anchor=f"{kind} to {target}",
            )

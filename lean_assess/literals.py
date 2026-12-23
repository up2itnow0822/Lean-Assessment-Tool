"""Advisory source checks for explicitly annotated, single-literal programs."""

from __future__ import annotations

from dataclasses import dataclass, field

from .evidence import Emitter
from .model import Token, Unit
from .prop_types import typed_binders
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
BOOLS = {"true", "false", "Bool.true", "Bool.false"}
EXAMPLES = {
    "String": 'a quoted string such as "ready"',
    "Char": "a single character such as 'x'",
    "Bool": "true or false",
    "Unit": "()",
    "Nat": "a nonnegative whole number such as 2",
}
CONVERSIONS = {
    "Coe",
    "CoeHead",
    "CoeTail",
    "CoeOut",
    "CoeDep",
    "CoeT",
    "OfNat",
    "OfScientific",
    "Neg",
}


def _unwrapped(tokens: list[Token]) -> list[Token]:
    # Only one or two inner tokens can match. Preserve the unit constructor ().
    left, right = 0, len(tokens)
    while right - left > 2 and tokens[left].value == "(" and tokens[right - 1].value == ")":
        left += 1
        right -= 1
    return tokens[left:right]


def _two_token_kind(first: Token, second: Token) -> str | None:
    if first.value == "(" and second.value == ")":
        return "Unit"
    if first.value == "-" and second.kind == "number":
        return "decimal" if "." in second.value else "negative numeral"
    return None


def _kind(body: list[Token]) -> str | None:
    if len(body) == 2:
        return _two_token_kind(*body)
    if len(body) != 1:
        return None
    t = body[0]
    if t.value in BOOLS:
        return "Bool"
    if t.kind == "number":
        return "decimal" if "." in t.value else "numeral"
    if t.value.startswith(('literal:"', "literal:r")):
        return "String"
    if t.value.startswith("literal:'"):
        return "Char"
    return None


def _rebindings(tokens: list[Token]) -> set[str]:
    """Prefer silence if a binder shadows a name or a conversion is in scope."""
    names = {name for name, _ in typed_binders(tokens) if name in TYPES or name in BOOLS}
    conversion = False
    for t in tokens:
        if t.value.removeprefix("_root_.") in CONVERSIONS:
            conversion = True
        elif t.value in {"]", "where", ":="}:
            conversion = False
        elif conversion and t.value in TYPES:
            names.add(t.value)
    return names


@dataclass
class LiteralScope:
    """Share small immutable snapshots. A later variable must not hide earlier warnings."""

    sections: dict[int, set[str]] = field(default_factory=dict)
    aliases: dict[str, set[str]] = field(default_factory=dict)
    visible: frozenset[str] = frozenset()

    def _refresh(self, namespace: str) -> None:
        active: set[str] = set()
        for names in self.sections.values():
            active.update(names)
        for prefix in ("", *(namespace[: i + 1] for i, c in enumerate(namespace) if c == ".")):
            active.update(self.aliases.get(prefix, ()))
        self.visible = frozenset(active)

    def directive(self, cmd: Command, scope: Scope) -> None:
        depth = len(scope.stack)
        if cmd.kind in {"variable", "variable?"}:
            names = _rebindings(cmd.rest)
            if names:
                self.sections.setdefault(depth, set()).update(names)
        elif cmd.kind == "end":
            self.sections = {i: s for i, s in self.sections.items() if i <= depth}
        if self.sections or self.aliases or self.visible:
            self._refresh(scope.namespace)

    def record(self, unit: Unit, cmd: Command, scope: Scope) -> None:
        prefix, dot, name = unit.name.rpartition(".")
        if name in TYPES or name in BOOLS:
            self.aliases.setdefault(prefix + dot, set()).add(name)
            self._refresh(scope.namespace)
        if unit.kind == "instance" and (names := _rebindings(unit.header)):
            depth = len(scope.stack) if "local" in cmd.modifiers else 0
            self.sections.setdefault(depth, set()).update(names)
            self._refresh(scope.namespace)
        unit.literal_overrides = self.visible


def _value(unit: Unit, target: str) -> list[Token]:
    body = _unwrapped(unit.body)
    if len(body) >= 2 and body[0].value == "by" and body[1].value == "exact":
        body = _unwrapped(body[2:])
    if len(body) >= 3 and body[-2].value == ":" and body[-1].value == target:
        body = _unwrapped(body[:-2])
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
    if len(result) != 1 or result[0].value not in TYPES:
        return None
    return result[0].value, colon


def _mismatch(unit: Unit) -> tuple[list[Token], str, str] | None:
    annotation = _annotation(unit)
    if not annotation:
        return None
    target, colon = annotation
    body = _value(unit, target)
    kind = _kind(body)
    if not kind or target in ACCEPTS[kind]:
        return None
    shadowed = unit.literal_overrides | _rebindings(unit.tokens[:colon])
    if target in shadowed or body[0].value in shadowed:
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

"""Names used for source-only proof resolution. Keep the source spelling in reports."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field

from .identifiers import canonical, first_component
from .model import Token
from .syntax import Command


@dataclass(frozen=True, slots=True)
class TypeParameter:
    """A result determined by a named type argument. @ includes implicit binders."""

    name: str
    preceding: tuple[str, ...] | None
    all_preceding: tuple[str, ...]
    relation: bool = False


@dataclass(frozen=True, slots=True)
class Shape:
    """The explicit fields of a known data constructor, in declaration order."""

    fields: tuple[tuple[str, bool], ...]
    implicits: int = 0
    constructor: str = "mk"


@dataclass(frozen=True, slots=True)
class Declaration:
    predicate: bool
    protected: bool = False
    parameter: TypeParameter | None = None
    builtin_bool: bool = False
    receiver_type: str = ""
    shape: Shape | None = None


Exports = dict[str, Declaration]


def _merge(target: Exports, source: Exports) -> None:
    for name, decl in source.items():
        if target.setdefault(name, decl) != decl:
            # Conflicting exports cannot establish a proof in either order.
            target[name] = Declaration(False)


@dataclass(slots=True)
class ModuleNames:
    """A public signature and a private implementation can see different types."""

    public: Exports = field(default_factory=dict)
    internal: Exports = field(default_factory=dict)

    def register(self, key: str, decl: Declaration, fields: Exports, public: bool) -> None:
        self.internal[key] = decl
        self.internal.update(fields)
        if public:
            self.public[key] = decl
            self.public.update(fields)

    def include(self, source: ModuleNames, public: bool, include_private: bool) -> None:
        _merge(self.internal, source.internal if include_private else source.public)
        if public:
            _merge(self.public, source.public)


ImportIndex = dict[str, ModuleNames]


@dataclass(slots=True)
class Record:
    """A structure signature and its default value positions before projection."""

    projections: Exports = field(default_factory=dict)
    defaults: list[tuple[int, int, bool]] = field(default_factory=list)
    shape: Shape | None = None
    inferred: bool = False


@dataclass
class Opening:
    prefix: str
    depth: int
    hidden: frozenset[str] = frozenset()
    selected: dict[str, str] | None = None
    scoped_only: bool = False

    def target(self, name: str) -> str | None:
        if self.scoped_only:
            return None
        if self.selected is not None:
            if name in self.selected:
                return self.prefix + self.selected[name]
            segment = first_component(name)
            original = self.selected.get(segment)
            return self.prefix + original + name[len(segment) :] if original else None
        return None if name in self.hidden else self.prefix + name


def _rename(tokens: list[Token]) -> dict[str, str]:
    names = {}
    for i in range(0, len(tokens), 4):
        group = tokens[i : i + 4]
        if len(group) < 3 or group[1].value not in {"→", "->"}:
            return {}
        if len(group) == 4 and group[3].value != ",":
            return {}
        names[canonical(group[2].value)] = canonical(group[0].value)
    return names


def _unrestricted(tokens: list[Token], depth: int, scoped: bool = False) -> Iterator[Opening]:
    if all(t.kind == "ident" for t in tokens):
        for t in tokens:
            yield Opening(
                canonical(t.value).removeprefix("_root_.") + ".", depth, scoped_only=scoped
            )


def _openings(tokens: list[Token], depth: int) -> Iterator[Opening]:
    if not tokens or tokens[0].kind != "ident":
        return
    if tokens[0].value == "scoped":
        yield from _unrestricted(tokens[1:], depth, True)
        return
    prefix = canonical(tokens[0].value).removeprefix("_root_.") + "."
    mode = tokens[1].value if len(tokens) > 1 else ""
    if mode == "(" and tokens[-1].value == ")":
        yield Opening(
            prefix, depth, selected={canonical(t.value): canonical(t.value) for t in tokens[2:-1]}
        )
    elif mode == "hiding":
        yield Opening(prefix, depth, hidden=frozenset(canonical(t.value) for t in tokens[2:]))
    elif mode == "renaming":
        yield Opening(prefix, depth, selected=_rename(tokens[2:]))
    else:
        yield from _unrestricted(tokens, depth)


@dataclass
class OpenNames:
    active: list[Opening] = field(default_factory=list)
    current: list[Opening] = field(default_factory=list)
    pending: list[Opening] = field(default_factory=list)

    def update(self, cmd: Command, depth: int) -> None:
        """An 'open … in' applies to just the following command, including chained opens."""
        self.current, self.pending = self.pending, []
        if cmd.kind == "end":
            self.active = [o for o in self.active if o.depth <= depth]
        if cmd.kind != "open":
            return
        tokens = cmd.rest
        temporary = bool(tokens and tokens[-1].value == "in")
        if temporary:
            tokens.pop()
            self.pending = self.current
        dest = self.pending if temporary else self.active
        for entry in _openings(tokens, depth):
            if len(dest) >= 128:
                break
            dest.append(entry)

    def scopes(self) -> set[str]:
        """Plain opens and hiding activate syntax. Selective lists and renaming do not."""
        return {o.prefix for o in (*self.active, *self.current) if o.selected is None}

    def candidates(self, name: str) -> Iterator[tuple[str, bool]]:
        for o in (*self.active, *self.current):
            if label := o.target(name):
                yield label, o.selected is not None

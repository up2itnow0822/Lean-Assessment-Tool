"""Names used for source-only proof resolution. Keep the source spelling in reports."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, field, replace
from typing import NamedTuple

from .identifiers import canonical, components, first_component, parent_name
from .model import Token
from .notation_forms import Form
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
    """Known fields. A missing constructor permits named initializers only."""

    fields: tuple[tuple[str, bool | None], ...]
    implicits: tuple[str, ...] = ()
    constructor: str | None = "mk"
    field_types: tuple[str, ...] = ()
    named: Shape | None = None


@dataclass(frozen=True, slots=True)
class Arity:
    """Admissible counts of ordinary arguments at a type or predicate use."""

    required: int
    total: int

    def accepts(self, supplied: int) -> bool:
        return self.required <= supplied <= self.total

    def applied(self, supplied: int) -> Arity | None:
        """Defaulted trailing positions are filled once the call is complete."""
        if supplied > self.total:
            return None
        if supplied >= self.required:
            return Arity(0, 0)
        return Arity(self.required - supplied, self.total - supplied)

    def followed_by(self, rest: Arity) -> Arity:
        last = self.total + rest.required if rest.required else self.required
        return Arity(last, self.total + rest.total)


class TypeSlot(NamedTuple):
    name: str
    implicit: bool
    variable: str = ""
    nested: bool = False


class TypeArguments(NamedTuple):
    """Parameters that directly constrain an implicit type, and the result type."""

    slots: tuple[TypeSlot, ...]
    result: tuple[str, ...]
    # Only an atomic result α has the same proof role as an argument of type α.
    # A wrapper such as PLift α has an independent role.
    direct_result: str
    same_input_type: bool = False


class Uses(NamedTuple):
    """Free variables and those whose inferred types also enter a term."""

    names: tuple[str, ...] = ()
    retained: tuple[str, ...] = ()


class InputLinks(NamedTuple):
    """Original binder positions survive grouping, supplying and saving a function."""

    slot: int
    domain: frozenset[int]
    initializer: frozenset[int]


@dataclass(frozen=True, slots=True)
class Parameter:
    """A function input. Unknown roles keep their place without hiding anything."""

    name: str
    proof: bool | None
    implicit: bool = False
    receiver: bool = False
    generalized: bool = False
    # Some packaged signatures record roles but omit default information.
    defaulted: bool | None = None
    domain: Uses = Uses()
    initializer: Uses = Uses()
    links: InputLinks | None = None
    shape: Shape | None = None

    @property
    def depends_on(self) -> tuple[str, ...]:
        """Names as written in this domain, before any arguments are supplied."""
        return self.domain.names


Parameters = tuple[Parameter, ...]
PatternFields = tuple[tuple[str, str, Parameters], ...]


@dataclass(frozen=True, slots=True)
class Signature:
    """The ordinary argument positions in one explicitly typed call."""

    inputs: Parameters
    proves: bool = False


@dataclass(frozen=True, slots=True)
class Declaration:
    predicate: bool
    protected: bool = False
    parameter: TypeParameter | None = None
    builtin_bool: bool = False
    receiver_type: str = ""
    shape: Shape | None = None
    witness: bool = False
    arity: Arity | None = None
    inputs: Parameters = ()
    class_slots: tuple[tuple[str, int], ...] = ()
    operation: str = ""
    proposition_input: bool = False
    # An alias for a type such as State → Prop is data. A value of
    # that type can be used as a predicate once its arguments are supplied.
    predicate_domain: Arity | None = None
    # Only inhabitants of a function type accept its arguments.
    function_domain: Parameters = ()
    # The result of a function alias may have its own method namespace.
    function_result: str = ""
    polymorphic_product: bool = False
    data_family: bool = False
    # Follow an alias only after checking the written owner for the method.
    alias_of: str = ""
    element_type: str = ""
    # Parameters after projection through an actual record. A direct
    # @Record.field call can have additional type and instance inputs.
    field_inputs: Parameters = ()
    # Only on a bound value. Inferring a type from this value can
    # retain references from an optParam annotation inside a later type.
    initializer: Uses = Uses()
    # For a directly matched constructor, each explicit label can supply
    # the nominal receiver type or the inputs of a function value.
    pattern_fields: PatternFields = ()
    type_arguments: TypeArguments | None = None
    # A known data result need not have a specific receiver type.
    data_result: bool = False
    # In the library table, a complete method call can return the receiver type.
    updated_type: str = ""
    # The result may change collection (List → Option) while retaining
    # exactly the same element type. A generic map has no such guarantee.
    element_result: str = ""
    # Inputs of a returned item, such as Rate in a function returning Option Rate.
    result_element_inputs: Parameters = ()
    # A pattern may select a field containing evidence or data. A collection
    # may supply a callable element with its own argument roles.
    components: tuple[Declaration, ...] = ()

    @property
    def has_inputs(self) -> bool:
        return bool(self.inputs or self.field_inputs)


def member_owners(
    find: Callable[[str, int | None], Declaration | None], owner: str
) -> Iterator[str]:
    """Prefer the written owner and bound the work on cyclic aliases."""
    for _ in range(12):
        yield owner
        decl = find(owner, None)
        if not decl or not decl.alias_of:
            break
        owner = decl.alias_of


def projected_member(
    find: Callable[[str, int | None], Declaration | None], owner: str, label: str
) -> Declaration | None:
    for candidate in member_owners(find, owner):
        if direct := find(candidate + "." + label, None):
            return direct
    return None


def projection(
    find: Callable[[str, int | None], Declaration | None], receiver: Declaration, path: str
) -> Declaration | None:
    """Follow the members of a known receiver in declaration order."""
    for _ in range(12):
        if not receiver.receiver_type:
            break
        part = first_component(path)
        member = projected_member(find, receiver.receiver_type, part)
        if member is None:
            break
        # A unary projection such as List.head? has no arguments left.
        # Keep its element type for subsequent selectors in the same name.
        if member.element_result and member.receiver_type and receiver.components:
            member = replace(member, components=receiver.components)
        receiver = member
        if part == path:
            return receiver
        path = path[len(part) + 1 :]
    return None


def named_receiver(
    find: Callable[[str, int | None], Declaration | None], name: str
) -> Declaration | None:
    """Resolve a global collection or its projections before a method."""
    owner = parent_name(name)
    for _ in range(12):
        if not owner or owner == "_root_":
            break
        if value := find(owner, None):
            if value.arity != Arity(0, 0):
                break
            tail = parent_name(name)[len(owner) + 1 :]
            if not tail:
                return value
            if value.components:
                result = projection(find, value, tail)
                if result and result.element_result and result.components:
                    return result
            break
        owner = parent_name(owner)
    return None


Exports = dict[str, Declaration]


class Variable(NamedTuple):
    depth: int
    declaration: Declaration
    implicit: bool
    proof: bool | None
    dependencies: tuple[str, ...]
    position: int
    generalized: bool = False
    defaulted: bool | None = None
    domain: Uses = Uses()


@dataclass(slots=True)
class Namespaces:
    """Store each namespace component once, including the parents of dotted names."""

    children: dict[tuple[int, str], int] = field(default_factory=dict)
    masks: list[int] = field(default_factory=lambda: [0])

    def add(self, name: str, mask: int = 1) -> None:
        node = 0
        for part in components(name):
            node = self.children.setdefault((node, part), len(self.masks))
            if node == len(self.masks):
                self.masks.append(mask)
            else:
                self.masks[node] |= mask

    def contains(self, name: str, mask: int = 1) -> bool:
        node = 0
        for part in components(name):
            node = self.children.get((node, part), 0)
            if not node:
                return False
        return bool(self.masks[node] & mask)


@dataclass(slots=True)
class ModuleNames:
    """A public signature and a private implementation can see different types."""

    public: Exports = field(default_factory=dict)
    internal: Exports = field(default_factory=dict)
    aliases: dict[str, set[str]] = field(default_factory=dict)
    namespaces: Namespaces = field(default_factory=Namespaces)
    inputs: set[str] = field(default_factory=set)
    ambiguous: set[str] = field(default_factory=set)
    leaves: set[str] = field(default_factory=set)
    syntax: list[tuple[str, Form]] = field(default_factory=list)
    alternatives: set[str] = field(default_factory=set)

    def register(self, key: str, decl: Declaration, fields: Exports, public: bool) -> None:
        if key in self.internal:
            self.ambiguous.add(key)
            # Preserve the name as a shadow. Its most recent declaration
            # cannot determine a method, even through a chain of aliases.
            decl = Declaration(False)
        self.internal[key] = decl
        self.leaves.add(key.rpartition(".")[2])
        if decl.has_inputs:
            self.inputs.add(key.rpartition(".")[2])
        self.inputs.update(k.rpartition(".")[2] for k, v in fields.items() if v.has_inputs)
        self.internal.update(fields)
        self.namespaces.add(key if fields else parent_name(key))
        if public:
            self.public[key] = decl
            self.public.update(fields)


@dataclass(slots=True)
class Record:
    """A structure signature and its default value positions before projection."""

    projections: Exports = field(default_factory=dict)
    defaults: list[tuple[int, int, bool]] = field(default_factory=list)
    shape: Shape | None = None
    inferred: bool = False
    implicit_fields: bool = False
    labels: set[int] = field(default_factory=set)
    constructors: list[int] = field(default_factory=list)
    field_starts: dict[str, int] = field(default_factory=dict)
    field_types: dict[int, int] = field(default_factory=dict)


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
            yield Opening(canonical(t.value) + ".", depth, scoped_only=scoped)


def _openings(tokens: list[Token], depth: int) -> Iterator[Opening]:
    if not tokens or tokens[0].kind != "ident":
        return
    if tokens[0].value == "scoped":
        yield from _unrestricted(tokens[1:], depth, True)
        return
    prefix = canonical(tokens[0].value) + "."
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

    def update(self, cmd: Command, depth: int, resolve: Callable[[str], list[str]]) -> None:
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
        self._extend(dest, tokens, depth, resolve)

    def inside(self, tokens: list[Token], resolve: Callable[[str], list[str]]) -> OpenNames:
        """Open additional names in one term without changing the enclosing command."""
        child = OpenNames(self.active, self.current.copy())
        child._extend(child.current, tokens, 0, resolve)
        return child

    @staticmethod
    def _extend(
        dest: list[Opening], tokens: list[Token], depth: int, resolve: Callable[[str], list[str]]
    ) -> None:
        for entry in _openings(tokens, depth):
            for prefix in resolve(entry.prefix[:-1]):
                if len(dest) >= 128:
                    return
                dest.append(replace(entry, prefix=prefix + "."))

    def selections(self) -> set[str]:
        """Explicitly selected names, including renamings in the current command."""
        return {key for o in (*self.active, *self.current) if o.selected for key in o.selected}

    def scopes(self) -> set[str]:
        """Plain opens and hiding activate syntax. Selective lists and renaming do not."""
        return {o.prefix for o in (*self.active, *self.current) if o.selected is None}

    def candidates(self, name: str) -> Iterator[tuple[str, bool]]:
        for o in (*self.active, *self.current):
            if label := o.target(name):
                yield label, o.selected is not None


@dataclass(frozen=True, slots=True)
class Registration:
    """The completed signature to publish once the declaration has been scanned."""

    typ: list[Token]
    body: int
    record: Record
    inputs: Parameters
    witness: bool

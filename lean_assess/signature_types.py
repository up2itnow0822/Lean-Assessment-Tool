"""Names, arities and dependencies common to source and library signatures."""

from __future__ import annotations

from dataclasses import dataclass
from typing import NamedTuple


@dataclass(frozen=True, slots=True)
class TypeParameter:
    """A result determined by a named type argument. @ includes implicit binders."""

    name: str
    preceding: tuple[str, ...] | None
    all_preceding: tuple[str, ...]
    relation: bool = False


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

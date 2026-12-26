"""Infer unannotated lambda inputs from intact uses at known call sites."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace

from .application_terms import application_groups
from .call_values import Value, choice, remaining
from .case_terms import alternatives
from .identifiers import canonical
from .model import Token
from .names import Parameters
from .signature_terms import annotated, pieces
from .type_arguments import matched_operands, partition_arguments
from .type_terms import group_indices, local_binding, matching_pairs


@dataclass
class Forwarded:
    """Collect consistent uses just for this lambda's binding sites."""

    bound: Callable[[Token], bool]
    identity: Callable[[Token], bool]
    callee: Callable[[list[list[Token]], int], Value]
    seen: dict[str, set[bool]] = field(default_factory=dict)

    def infer(self, slots: Parameters, body: list[Token], depth: int) -> Parameters:
        rest = self._read(body, None, depth)
        result = list(slots)
        for j in reversed(range(len(result))):
            item = result[j]
            roles = self.seen.pop(item.name, set())
            if item.proof is None and item.name != "_" and len(roles) == 1:
                result[j] = replace(item, proof=roles.pop())
        return tuple(result) + (rest.signature.inputs if rest.signature else ())

    def _use(self, term: list[Token], role: bool | None) -> None:
        if len(term) == 1 and role is not None and self.bound(term[0]):
            self.seen.setdefault(canonical(term[0].value), set()).add(role)

    def _read(self, section: list[Token], role: bool | None, depth: int) -> Value:
        if not section or depth >= 24:
            return Value()
        term, _ = annotated(section)
        self._use(term, role)
        if len(term) < 2 or term[0].value in {"fun", "λ", "by", "do"}:
            return Value()
        if local := local_binding(term):
            return self._read(local[-1], role, depth + 1)
        if arms := list(alternatives(term)):
            return choice([self._read(arm.result, role, depth + 1) for arm in arms])
        if chunks := list(pieces(term)):
            for part, required in chunks:
                self._read(part, required, depth + 1)
            return Value()
        return self._arguments(term, role, depth + 1)

    def _arguments(self, term: list[Token], role: bool | None, depth: int) -> Value:
        outer = group_indices(term, matching_pairs(term), 0, len(term))
        parts = application_groups(term, outer)
        explicit = bool(parts and parts[0][0].value == "@")
        parts = parts[int(explicit) :]
        if not parts:
            return Value()
        head = parts[0]
        if len(head) == 1 and self.identity(head[0]):
            return self._pass_through(parts[1:], explicit, role, depth)
        sig = self.callee(parts, depth).signature
        if not sig:
            return Value()
        args = list(matched_operands(sig.inputs, parts, explicit))
        if len(args) != len(parts):
            return Value()
        if len(head) > 1:
            self._read(head, None, depth)
        for p, arg in args:
            self._read(arg, p.proof, depth)
        return remaining(sig, parts, explicit)

    def _pass_through(
        self, args: list[list[Token]], explicit: bool, role: bool | None, depth: int
    ) -> Value:
        named, positional = partition_arguments(args)
        if explicit and "α" not in named:
            next(positional, None)
        value = named.pop("a", None) or next(positional, [])
        if named or next(positional, None):
            return Value()
        return self._read(value, role, depth)

"""Follow conditional functions and a returned local continuation."""

from __future__ import annotations

from collections.abc import Iterator

from .application_terms import application, atomic_arguments
from .atoms import atom_end
from .free_names import Captures
from .identifiers import canonical
from .model import Span
from .records import Projection
from .recursion import RecursiveGroups
from .syntax import FUN_ARROWS, outer_indices


class ResultHelpers:
    def __init__(self, n: Projection, bindings: RecursiveGroups):
        self.n = n
        self.bindings = bindings
        self.free_conditionals: set[int] | None = None
        self.evidence: set[Span] = set()
        self.t = n.tokens
        self.definitions: dict[str, tuple[int, int, int]] = {}
        self.remaining = 4 * len(self.t) + 96

    def record(self, first: int, stop: int, end: int) -> None:
        """Remember a direct let k := fun () => value within its own continuation."""
        if first + 7 >= stop or self.t[first].value != "let":
            return
        words = [t.value for t in self.t[first + 2 : first + 7]]
        if words[0] != ":=" or words[1] not in {"fun", "λ"}:
            return
        if words[2:4] != ["(", ")"] or words[4] not in FUN_ARROWS:
            return
        name = canonical(self.t[first + 1].value)
        self.definitions[name] = first + 7, stop, end

    def _local(self, first: int, end: int) -> Iterator[Span]:
        if first + 3 != end or self.t[first + 1].value != "(" or self.t[first + 2].value != ")":
            return
        name = canonical(self.t[first].value)
        saved = self.definitions.get(name)
        if not saved or not saved[1] <= first < saved[2]:
            return
        start, stop, limit = saved
        # Use only an unambiguous local spelling. Each reference must
        # be a direct call with unit, ruling out later rebinding.
        self.remaining -= limit - stop
        if self.remaining < 0:
            return
        self.definitions.pop(name)
        for i in range(stop, limit):
            if canonical(self.t[i].value) == name and (
                i + 2 >= limit or self.t[i + 1].value != "(" or self.t[i + 2].value != ")"
            ):
                return
        yield start, stop

    def _standard(self, at: int) -> bool:
        name = self.t[at].value
        if not self.n.scope_at(at).standard_conditional(name):
            return False
        if name.startswith("_root_."):
            return True
        if name in self.n.binders:
            return False
        if self.free_conditionals is None:
            free = Captures(self.n).free({"ite", "dite"}, self.bindings)
            self.free_conditionals = {i for i, _ in free}
        return at in self.free_conditionals

    def _conditional(self, first: int, end: int) -> Iterator[Span]:
        """The final two arguments of ite and dite determine the result."""
        explicit = self.t[first].value == "@"
        at = first + int(explicit)
        if at >= end or not self._standard(at):
            return
        i = at + 1
        fields = []
        for _ in range(5 if explicit else 3):
            stop = atom_end(self.n, i, end)
            if stop <= i:
                return
            fields.append((i, stop))
            i = stop
        if i == end:
            if self.t[at].value.removeprefix("_root_.") == "dite":
                # Each arm is itself a function of one hypothesis. That
                # parameter precedes all parameters of the result.
                self.evidence.update(fields[-2:])
            yield from fields[-2:]

    def _calls(self, name: int, stop: int, end: int) -> bool:
        after = stop + int(self.t[stop].value == ";")
        if not 1 <= end - after <= 96:
            return False
        call = application(self.t[after:end])
        return bool(
            call and call.name == canonical(self.t[name].value) and atomic_arguments(call.args)
        )

    def returned_loop(self, start: int, end: int) -> Span | None:
        """An untyped local loop can supply the whole result, without conversion."""
        group = self.bindings.groups.get(start)
        if not group or len(group) != 1:
            return None
        member = group[0]
        stop, sep = member.end, member.separator
        if not sep or stop >= end or member.proof or self.t[sep].value != ":=":
            return None
        if not self._calls(member.name, stop, end):
            return None
        header = self.t[member.name + 1 : sep]
        if any(header[k].value == ":" for k in outer_indices(header)):
            return None
        return sep + 1, stop

    def returned(self, first: int, end: int) -> Iterator[Span]:
        if self.definitions:
            yield from self._local(first, end)
        yield from self._conditional(first, end)

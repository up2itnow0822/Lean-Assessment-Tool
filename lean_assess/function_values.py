"""Resolve the argument list that survives a bounded local initializer."""

from __future__ import annotations

from .applications import Applications, Signature
from .call_groups import Supplied
from .free_names import Captures
from .identifiers import canonical
from .input_links import as_value
from .model import Span
from .records import Projection
from .recursion import RecursiveGroups


class FunctionValues(Applications):
    """One call may close and produce another function inside its initializer."""

    def __init__(self, projection: Projection, bindings: RecursiveGroups):
        super().__init__(projection)
        self.bindings = bindings
        self.grouped: dict[int, tuple[str, int]] = {}
        self.free_id: set[int] | None = None

    def _head_end(self, i: int) -> int:
        return self.grouped[i][1] if i in self.grouped else i + 1

    def _collect(
        self, i: int, end: int, line: int, indent: int, count: int
    ) -> tuple[Supplied, int]:
        """Stop at the end of this group, before any enclosing call or pipeline."""
        args = Supplied()
        for _ in range(count):
            self.remaining -= 1
            if self.remaining < 0 or i >= end or self._new_line(i, line, indent):
                break
            if self._word(i) == "(" and self._word(i + 2) == ":=":
                close = self.n.pairs.get(i, end)
                label = canonical(self._word(i + 1))
                if close >= end or label in args.named or label == "_":
                    return Supplied(), end
                args.named[label] = i + 3, close
                i = close + 1
                continue
            stop = self._limit(i, end)
            if stop <= i:
                break
            args.ordinary.append((i, stop))
            i = stop
        return args, i

    def _standard_id(self, i: int) -> bool:
        name = canonical(self._word(i))
        if name not in {"id", "_root_.id"} or name in self.n.binders:
            return False
        if self.n.scope_at(i).operation(name, self.n.binders) != "id":
            return False
        if name == "_root_.id":
            return True
        if self.free_id is None:
            self.free_id = {k for k, _ in Captures(self.n).free({"id"}, self.bindings)}
        return i in self.free_id

    def _identity(self, first: int, i: int) -> int | None:
        """Locate an identity applied to this callback in function position."""
        at = i - int(i > first and self._word(i - 1) == "@")
        after = self._head_end(i)
        while at > first and self._word(at - 1) == "(" and self.n.pairs.get(at - 1) == after:
            at -= 1
            after += 1
        return self._id_before(first, at)

    def _id_before(self, first: int, at: int) -> int | None:
        head = at - 1
        if self._word(head) == "_" and self._word(head - 2) == "@":
            head -= 1
        if head >= first and self._standard_id(head) and self._head(first, head):
            return head
        return None

    def _initializer(self, first: int, i: int) -> tuple[int, int, list[Span]] | None:
        """Read outward from a known head to `let name :=`, never across siblings.

        Each enclosing pair closes a group. An unshadowed `id` also
        takes its argument as a value before applying further arguments.
        """
        head = i - int(i > first and self._word(i - 1) == "@")
        after = self._head_end(i)
        layers = []
        while first < head and i - head < 65:
            if self._word(head - 1) == "(":
                head -= 1
                close = self.n.pairs.get(head, -1)
                layers.append((after, close))
                after = close + 1
            elif (identity := self._id_before(first, head)) is not None:
                layers.append((after, after))
                head = identity - int(self._word(identity - 1) == "@")
            else:
                break
        start = head - 3
        stop = self.initializers.get(start, head)
        if start < first or self._word(start) != "let" or self._word(head - 1) != ":=":
            return None
        # _collect charges one step per argument and skips matched
        # groups. An enclosed proof can be long even for a single input.
        if stop <= i:
            return None
        layers.append((after, stop))
        return start, stop, layers

    def _residual(self, i: int, layers: list[Span], sig: Signature) -> Signature | None:
        """Fill defaults only when a group is evaluated, preserving `(@f)`."""
        explicit = self._word(i - 1) == "@"
        inputs = sig.inputs
        for depth, (a, b) in enumerate(layers):
            if b < a or not inputs:
                return None
            if a != b:
                args, end = self._collect(a, b, self.t[i].line, self._indent(i), len(inputs))
                if end != b:
                    return None
                inputs = args.residual(inputs, explicit)
            elif depth == 0:
                inputs = as_value(inputs, explicit)
            explicit = False
        return Signature(inputs, sig.proves) if inputs else None

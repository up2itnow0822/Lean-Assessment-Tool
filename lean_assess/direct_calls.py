"""Map direct applications to written or compiler-recorded function parameters."""

from __future__ import annotations

from dataclasses import dataclass, field

from .applications import Applications
from .identifiers import canonical, first_component
from .local_scopes import Shadows
from .model import Span
from .names import Parameter, Parameters
from .records import Projection
from .recursion import RecursiveGroups


@dataclass
class Arguments:
    """A single application group. Lean fills named positions before positional ones."""

    ordinary: list[Span] = field(default_factory=list)
    named: dict[str, Span] = field(default_factory=dict)

    def bind(self, inputs: Parameters, explicit: bool, target: Projection) -> Parameters:
        supplied = []
        names = self.named.copy()
        remaining = []
        position = 0
        for p in inputs:
            if p.name in names:
                supplied.append((p, names.pop(p.name)))
            elif (explicit or not p.implicit) and position < len(self.ordinary):
                supplied.append((p, self.ordinary[position]))
                position += 1
            else:
                remaining.append(p)
        if names:
            return ()
        if self.named:
            target.reorder([span for _, span in supplied])
        for p, (a, b) in supplied:
            if p.proof is not None:
                target.argument(a, b, p.proof)
        return tuple(remaining)


def _next(inputs: Parameters, explicit: bool) -> Parameter | None:
    return next((p for p in inputs if explicit or not p.implicit), None)


class DirectCalls(Applications):
    def __init__(self, projection: Projection, bindings: RecursiveGroups):
        super().__init__(projection)
        self.bindings = bindings

    def selected(self) -> dict[str, Parameters]:
        """Resolve each spelling once in the implementation's visibility context."""
        start = self.n.body
        props = self.n.scope_at(start)
        names = {canonical(t.value) for t in self.t[start:] if t.kind == "ident"}
        if self.bindings.where is not None:
            names.difference_update(self.bindings.local_names[self.bindings.where])
        return {k: inputs for k in names if (inputs := props.call(k, self.n.binders))}

    def calls(self, shapes: dict[str, Parameters]) -> None:
        """A local variable may shadow the callee or its receiver."""
        if not shapes:
            return
        first, end = self.n.body, len(self.t)
        roots = {first_component(k) for k in shapes}
        shadowed = Shadows()
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            shadowed.advance(i)
            self.bindings.nested_parameters(i, roots, shadowed.active)
            name = canonical(self.t[i].value)
            if name in roots and (binder := self._binding_at(first, i)) is not None:
                shadowed.record(name, i, *self.shadow(binder, i, end))
            elif (
                name in shapes
                and i >= shadowed.active.get(first_component(name), 0)
                and self._head(first, i)
            ):
                self._direct(first, i, end, shapes[name])

    def _collect(
        self, i: int, end: int, line: int, indent: int, count: int
    ) -> tuple[Arguments, int]:
        """Stop at the end of this group, before any enclosing call or pipeline."""
        args = Arguments()
        for _ in range(count):
            self.remaining -= 1
            if self.remaining < 0 or i >= end or self._new_line(i, line, indent):
                break
            if self._word(i) == "(" and self._word(i + 2) == ":=":
                close = self.n.pairs.get(i, end)
                label = canonical(self._word(i + 1))
                if close >= end or label in args.named or label == "_":
                    return Arguments(), end
                args.named[label] = i + 3, close
                i = close + 1
                continue
            stop = self._limit(i, end)
            if stop <= i:
                break
            args.ordinary.append((i, stop))
            i = stop
        return args, i

    def _last(self, first: int, left: int, i: int, indent: int, param: Parameter) -> None:
        end = len(self.t)
        if self._word(i) in {"<|", "$"} or (
            self._word(i) in {"do", "by"} and not self._new_line(i, self.t[left].line, indent)
        ):
            start = i + int(self._word(i) in {"<|", "$"})
            stop = self._operand(start, end, indent)
            if param.proof is not None and start < stop:
                self.n.argument(start, stop, param.proof)
        else:
            self._forwarded(first, left, i, param.proof, False)

    def _complete_group(self, args: Arguments, inputs: Parameters, i: int, end: int) -> bool:
        if len(args.named) + len(args.ordinary) != len(inputs):
            return False
        return self._limit(i, end) == i and self._word(i) not in {"by", "do", "<|", "$"}

    def _direct(self, first: int, name: int, end: int, inputs: Parameters) -> None:
        head = self.t[name]
        indent = self._indent(name)
        indent = max(indent - int(head.column == indent), self.do_indent.get(name, 0))
        explicit = name > first and self._word(name - 1) == "@"
        # With @, Lean also supplies positions for generalized parameters.
        # Require a complete group so uncertain prefixes cannot shift values.
        generalized = explicit and any(p.generalized for p in inputs)
        left, i = name - int(explicit), name + 1
        while inputs and self.remaining > 0:
            bounds = self._unwrap(first, left, i)
            if not bounds:
                return
            left, right = bounds
            args, i = self._collect(right, end, head.line, indent, len(inputs))
            if generalized and not self._complete_group(args, inputs, i, end):
                return
            if i == right:
                if param := _next(inputs, explicit):
                    self._last(first, left, i, indent, param)
                return
            inputs = args.bind(inputs, explicit, self.n)

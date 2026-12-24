"""Map direct applications to written or compiler-recorded function parameters."""

from __future__ import annotations

from .applications import Applications, Supplied
from .identifiers import canonical, first_component
from .local_scopes import Shadows
from .model import Token
from .names import Parameter, Parameters
from .records import Projection
from .recursion import RecursiveGroups
from .syntax import outer_indices
from .type_terms import ARROWS, arrow_domains, typed_binders


def _next(inputs: Parameters, explicit: bool) -> Parameter | None:
    return next((p for p in inputs if explicit or not p.implicit), None)


class DirectCalls(Applications):
    def __init__(self, projection: Projection, bindings: RecursiveGroups):
        super().__init__(projection)
        self.bindings = bindings
        self.methods: dict[str, set[str]] = {}
        self.grouped: dict[int, tuple[str, int]] = {}
        self.ascribed: dict[int, Parameters] = {}

    def _ascribed(self, a: int, b: int, field: str) -> Parameters:
        """Allow a receiver whose type is explicit inside a complete group."""
        if b - a > 96:
            return ()
        section = self.t[a:b]
        show = self._word(a) == "show"
        for k in outer_indices(section):
            word = section[k].value
            if word in {"=>", ":=", ";", "let", "have", "fun", "λ", "by"}:
                break
            if word != ("from" if show else ":"):
                continue
            typ = section[1:k] if show else section[k + 1 :]
            if not typ or any(typ[i].value in ARROWS | {"×", "⊕"} for i in outer_indices(typ)):
                break
            props = self.n.scope_at(a)
            return props.method(props.binding(typ, self.n.binders), canonical(field))
        return ()

    def _grouped(self, start: int) -> None:
        """In (xs).head the method name and receiver are separate tokens."""
        for i, stop in self.n.pairs.items():
            if i < start or self._word(i) != "(" or self._word(stop + 1) != ".":
                continue
            if stop + 2 >= len(self.t) or self.t[stop + 2].kind != "ident":
                continue
            a, b = i + 1, stop
            while self.n.pairs.get(a) == b - 1 and self._word(a) == "(":
                a, b = a + 1, b - 1
            if a + 1 == b and self.t[a].kind == "ident":
                label = canonical(self._word(a) + "." + self._word(stop + 2))
                self.grouped[i] = label, stop + 3
            elif inputs := self._ascribed(a, b, self._word(stop + 2)):
                self.grouped[i] = "", stop + 3
                self.ascribed[i] = inputs

    def selected(self) -> dict[str, Parameters]:
        """Resolve each spelling once in the implementation's visibility context."""
        start = self.n.body
        props = self.n.scope_at(start)
        names = {canonical(t.value) for t in self.t[start:] if t.kind == "ident"}
        self._grouped(start)
        names.update(label for label, _ in self.grouped.values() if label)
        for label in names:
            root = first_component(label)
            if root != label and props.may_have_inputs(label):
                self.methods.setdefault(root, set()).add(label)
        if self.bindings.where is not None:
            names.difference_update(self.bindings.local_names[self.bindings.where])
        return {k: inputs for k in names if (inputs := props.call(k, self.n.binders))}

    def _receiver(self, key: str, typ: list[Token], at: int) -> dict[str, Parameters]:
        """Resolve qualified uses in the scope of an explicitly typed local."""
        uses = self.methods.get(canonical(key))
        if not uses or not typ or arrow_domains(typ):
            return {}
        self.remaining -= len(uses)
        if self.remaining < 0:
            return {}
        props = self.n.scope_at(at)
        local = {canonical(key): props.binding(typ, self.n.binders)}
        return {k: inputs for k in uses if (inputs := props.call(k, local))}

    def receivers(
        self, header: list[Token], at: int, *, bare: bool = False
    ) -> dict[str, Parameters]:
        result = {}
        if not self.methods:
            return result
        for name, typ in typed_binders(header, bare=bare):
            result.update(self._receiver(name, typ, at))
        return result

    def local_receiver(self, start: int, assign: int, first: int) -> None:
        key = start + 1 + int(self._word(start + 1) == "mut")
        if self._word(key + 1) != ":" or key + 2 >= assign:
            return
        shapes = self._receiver(self._word(key), self.t[key + 2 : assign], start)
        if shapes:
            first, end = self.continuation(start, first, len(self.t))
            self.calls(first, end, shapes)

    def calls(self, first: int, end: int, shapes: dict[str, Parameters]) -> None:
        """A local variable may shadow the callee or its receiver."""
        if not shapes:
            return
        roots = {first_component(k) for k in shapes}
        shadowed = Shadows()
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            shadowed.advance(i)
            self.bindings.nested_parameters(i, roots, shadowed.active)
            name = self.grouped[i][0] if i in self.grouped else canonical(self.t[i].value)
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

    def _last(self, first: int, left: int, i: int, end: int, indent: int, param: Parameter) -> None:
        word = self._word(i) if i < end else ""
        if word in {"<|", "$"} or (
            word in {"do", "by"} and not self._new_line(i, self.t[left].line, indent)
        ):
            start = i + int(self._word(i) in {"<|", "$"})
            stop = self._operand(start, end, indent)
            if param.proof is not None and start < stop:
                self.n.argument(start, stop, param.proof)
        else:
            self._forwarded(first, left, i, param.proof, False)

    def _complete_group(self, args: Supplied, inputs: Parameters, i: int, end: int) -> bool:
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
        left = name - int(explicit)
        i = self.grouped[name][1] if name in self.grouped else name + 1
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
                    self._last(first, left, i, end, indent, param)
                return
            inputs = args.bind(inputs, explicit, self.n)

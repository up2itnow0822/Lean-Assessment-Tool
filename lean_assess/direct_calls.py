"""Map direct applications to written or compiler-recorded function parameters."""

from __future__ import annotations

from dataclasses import dataclass, field

from .applications import Applications, Signature, Supplied
from .free_names import Captures
from .identifiers import canonical, first_component
from .model import Token
from .names import Exports, Parameter, Parameters
from .receivers import Receivers
from .records import Projection
from .recursion import RecursiveGroups
from .resolution import DATA
from .type_terms import arrow_domains, group_span, typed_binders


def _next(inputs: Parameters, explicit: bool) -> Parameter | None:
    return next((p for p in inputs if explicit or not p.implicit), None)


@dataclass(slots=True)
class Binding:
    first: int
    end: int
    calls: dict[str, Signature] = field(default_factory=dict)


@dataclass
class CallScopes:
    """The nearest binding wins, including one without a known signature."""

    outer: dict[str, Parameters]
    locals: dict[int, Binding]
    opened: dict[int, Parameters]
    active: dict[str, list[Binding]] = field(default_factory=dict)
    pending: dict[int, list[tuple[str, Binding]]] = field(default_factory=dict)

    def __post_init__(self):
        self.names = {first_component(k) for k in self.outer}
        for binding in self.locals.values():
            self.names.update(first_component(k) for k in binding.calls)

    def advance(self, i: int) -> None:
        for name, binding in self.pending.pop(i, ()):
            self.active.setdefault(name, []).append(binding)

    def bind(self, i: int, name: str, binding: Binding) -> None:
        if binding.first >= binding.end:
            return
        if binding.first <= i:
            self.active.setdefault(name, []).append(binding)
        else:
            self.pending.setdefault(binding.first, []).append((name, binding))

    def lookup(self, i: int, label: str) -> Signature | None:
        stack = self.active.get(first_component(label))
        while stack and stack[-1].end <= i:
            stack.pop()
        if stack:
            return stack[-1].calls.get(label)
        inputs = self.opened.get(i, self.outer.get(label))
        return Signature(inputs) if inputs else None


class DirectCalls(Applications):
    def __init__(self, projection: Projection, bindings: RecursiveGroups):
        super().__init__(projection)
        self.bindings = bindings
        self.methods: dict[str, set[str]] = {}
        self.local_calls: dict[int, dict[str, Signature]] = {}
        self.grouped: dict[int, tuple[str, int]] = {}
        self.ascribed: dict[int, Parameters] = {}
        self.opened: dict[int, Parameters] = {}
        self.passed: dict[int, Signature] = {}
        self.free_id: set[int] | None = None

    def _grouped(self, start: int) -> None:
        for i, member, label, receiver in Receivers(self.n).grouped_receivers(start):
            if receiver is None:
                self.grouped[i] = label, member + 1
            elif inputs := self.n.scope_at(i).method(receiver, label):
                self.grouped[i] = "", member + 1
                self.ascribed[i] = inputs

    def _spelling(self, i: int) -> str:
        """A parenthesized receiver and its member can form one name."""
        return self.grouped[i][0] if i in self.grouped else canonical(self.t[i].value)

    def _term_calls(self, selected: dict[str, Parameters]) -> None:
        """The same name can acquire a different signature for just one term."""
        for i, scope in self.n.expression_scopes.items():
            if i < self.n.body or i in self.n.open_labels:
                continue
            name = self._spelling(i)
            if not name or name in self.bindings.where_names:
                continue
            params = scope.call(name, self.n.binders)
            if params or name in selected:
                selected.setdefault(name, ())
                self.opened[i] = params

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
        names.difference_update(self.bindings.where_names)
        selected = {k: inputs for k in names if (inputs := props.call(k, self.n.binders))}
        self._term_calls(selected)
        return selected

    def _receiver(self, key: str, typ: list[Token], at: int) -> dict[str, Parameters]:
        """Resolve qualified uses in the scope of an explicitly typed local."""
        key = canonical(key)
        if key not in self.methods or not typ or arrow_domains(typ):
            return {}
        binding = self.n.scope_at(at).binding(typ, self.n.binders)
        return self._methods(key, {key: binding}, at)

    def _methods(self, key: str, local: Exports, at: int) -> dict[str, Parameters]:
        uses = self.methods.get(key)
        if not uses:
            return {}
        self.remaining -= len(uses)
        if self.remaining < 0:
            return {}
        props = self.n.scope_at(at)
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

    def local(self, start: int, assign: int, helpers: dict[str, Signature]) -> None:
        """Record the call signatures supplied by this local name."""
        key = start + 1 + int(self._word(start + 1) == "mut")
        if self._word(key + 1) == ":" and key + 2 < assign:
            shapes = self._receiver(self._word(key), self.t[key + 2 : assign], start)
            helpers.update({k: Signature(v) for k, v in shapes.items()})
        if helpers:
            self.local_calls[key] = helpers

    def _residual(self, i: int, stop: int, sig: Signature) -> Signature | None:
        """A local alias may pre-apply ordinary positional arguments."""
        if stop <= i or stop > i + 65:
            return None
        if stop == i + 1:
            return sig
        j = i + 1
        for k, slot in enumerate(sig.inputs):
            if slot.implicit:
                continue
            end = self._limit(j, stop)
            if not j < end <= stop:
                break
            if end == stop:
                rest = sig.inputs[k + 1 :]
                if any(not p.implicit for p in rest):
                    return Signature(rest, sig.proves)
                break
            j = end
        return None

    def _alias_bounds(self, first: int, i: int) -> tuple[int, int, int] | None:
        """Only parentheses around the entire initializer are transparent."""
        head = i
        while head > first and self._word(head - 1) == "(":
            head -= 1
        start = head - 3
        if start < first or self._word(start) != "let" or self._word(head - 1) != ":=":
            return None
        stop = self.initializers.get(start, head)
        call, end = group_span(self.t, self.n.pairs, head, stop)
        return (start, end, stop) if call == i else None

    def _alias(
        self, first: int, i: int, signature: Signature, scopes: CallScopes | None = None
    ) -> bool:
        """Only a complete initializer can pass on the remaining inputs."""
        bounds = self._alias_bounds(first, i)
        if bounds is None:
            return False
        start, limit, stop = bounds
        name = self.t[start + 1]
        if name.kind != "ident" or name.value == "_":
            return False
        rest = self._residual(i, limit, signature)
        if not rest:
            return False
        key = canonical(name.value)
        if scopes is None:
            self.local_calls[start + 1] = {key: rest}
        else:
            begin, end = self.continuation(start, stop, len(self.t))
            scopes.names.add(key)
            scopes.bind(i, key, Binding(begin, end, {key: rest}))
        # Also check any arguments supplied by this initializer itself.
        return limit == i + 1

    def _index(self) -> dict[int, Binding]:
        """A later let can shadow a function without declaring its own type."""
        bindings = {}
        if self.local_calls:
            for start in sorted(self.initializers, reverse=True):
                key = start + 1 + int(self._word(start + 1) == "mut")
                first, stop = self.continuation(start, self.initializers[start], len(self.t))
                if helpers := self.local_calls.get(key):
                    bindings[key] = Binding(first, stop, helpers)
        return bindings

    def _bind(self, scopes: CallScopes, i: int, name: str, first: int, end: int) -> bool:
        if name not in scopes.names:
            return False
        if binding := scopes.locals.get(i):
            scopes.bind(i, name, binding)
            return True
        if (binder := self._binding_at(first, i)) is None:
            return False
        start, stop = self.shadow(binder, i, end)
        scopes.bind(i, name, Binding(start, stop))
        return True

    def _advance(self, scopes: CallScopes, i: int) -> None:
        """Introduce local binders before resolving an occurrence at this position."""
        scopes.advance(i)
        hidden: dict[str, int] = {}
        self.bindings.nested_parameters(i, scopes.names, hidden)
        for key, stop in hidden.items():
            scopes.bind(i, key, Binding(i, stop))

    def calls(
        self, first: int, end: int, shapes: dict[str, Parameters], *, local: bool = False
    ) -> None:
        """Visit each token once across all local signatures in this region."""
        if not shapes and not (local and self.local_calls):
            return
        scopes = CallScopes(shapes, self._index() if local else {}, self.opened if local else {})
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            self._advance(scopes, i)
            name = self._spelling(i)
            if self._bind(scopes, i, name, first, end):
                continue
            sig = scopes.lookup(i, name)
            if sig and (not local or not self._extend(scopes, first, i, sig)):
                self.apply_signature(first, i, end, sig)

    def _extend(self, scopes: CallScopes, first: int, i: int, sig: Signature) -> bool:
        """Propagate a local signature through a simple chain of aliases."""
        return self._alias(first, i, sig, scopes)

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
        at = i
        while at > first and self._word(at - 1) == "(" and self.n.pairs.get(at - 1) == i + 1:
            at -= 1
            i += 1
        head = at - 1
        if self._word(head) == "_" and self._word(head - 2) == "@":
            head -= 1
        if head >= first and self._standard_id(head) and self._head(first, head):
            return head
        return None

    def apply_signature(self, first: int, i: int, end: int, sig: Signature) -> None:
        if not sig.proves and (identity := self._identity(first, i)) is not None:
            # id consumes the function first. Additional arguments
            # belong to the returned function, also in (id f) x.
            args = (Parameter("_", None, implicit=True), Parameter("_", False))
            self._direct(first, identity, end, args + sig.inputs)
            return
        if not self._head(first, i):
            # Preserve a resolved argument after a grouped lambda. Do not
            # treat the remaining tokens as inputs to the argument itself.
            if self._word(i - 1) == ")":
                self.passed[i] = sig
            return
        if sig.proves:
            self._apply(first, i, end, sig)
        else:
            self._direct(first, i, end, sig.inputs)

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

    def _outer_count(self, first: int, left: int, i: int, end: int, needed: int) -> bool:
        """Count arguments outside (@f x), including one trailing pipe or tactic."""
        while needed > 0:
            bounds = self._unwrap(first, left, i)
            if not bounds or bounds[1] == i:
                break
            left, right = bounds
            head = self.t[left]
            args, i = self._collect(right, end, head.line, self._indent(left), needed)
            if i == right:
                break
            needed -= len(args.ordinary) + len(args.named)
        if self._word(i) in {"by", "do", "<|", "$"}:
            needed -= 1
        if self._word(left - 1) == "|>":
            needed -= 1
        return needed == 0

    def _ambiguous(self, args: Supplied, inputs: Parameters) -> bool:
        """Allow a simple type specialization such as @choose Nat to stay partial."""
        if not any(p.generalized for p in inputs):
            return False
        if not args.ordinary or sum(p.implicit for p in inputs) != 1:
            return True
        a, b = args.ordinary[0]
        return b != a + 1 or self._word(a) not in DATA

    def _fits(
        self, bounds: tuple[int, int], left: int, i: int, args: Supplied, inputs: Parameters
    ) -> bool:
        first, end = bounds
        needed = len(inputs) - len(args.named) - len(args.ordinary)
        if not needed:
            return self._limit(i, end) == i and self._word(i) not in {"by", "do", "<|", "$"}
        if not self._ambiguous(args, inputs):
            return True
        if self.n.pairs.get(left - 1) == i:
            # @ applies only within the parentheses. Lean infers the
            # remaining implicit positions when the next group starts.
            rest = [p for p in inputs if p.name not in args.named][len(args.ordinary) :]
            needed = sum(not p.implicit for p in rest)
        return self._outer_count(first, left, i, end, needed)

    def _direct(self, first: int, name: int, end: int, inputs: Parameters) -> None:
        head = self.t[name]
        indent = self._indent(name)
        indent = max(indent - int(head.column == indent), self.do_indent.get(name, 0))
        explicit = name > first and self._word(name - 1) == "@"
        # With @, Lean also supplies positions for generalized parameters.
        # A partial call can continue outside the enclosing parentheses.
        left = name - int(explicit)
        i = self.grouped[name][1] if name in self.grouped else name + 1
        while inputs and self.remaining > 0:
            bounds = self._unwrap(first, left, i)
            if not bounds:
                return
            left, right = bounds
            if right != i:
                explicit = False
            args, i = self._collect(right, end, head.line, indent, len(inputs))
            if explicit and not self._fits((first, end), left, i, args, inputs):
                return
            if i == right:
                if param := _next(inputs, explicit):
                    self._last(first, left, i, end, indent, param)
                return
            inputs = args.bind(inputs, explicit, self.n)

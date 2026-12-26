"""Read proof arguments of explicit, directly called function parameters."""

from __future__ import annotations

from .applications import Signature
from .call_values import callback_signature
from .computed_calls import ComputedCalls
from .declaration_header import typed_assignment
from .direct_calls import DirectCalls
from .domain_names import Earlier
from .identifiers import canonical
from .input_roles import domains, explicit_inputs, lambda_binders, local_inputs
from .local_scopes import ASSIGNMENTS, Shadows
from .model import Token
from .names import Declaration, Exports
from .parameters import binder_groups
from .prop_types import PropNames
from .recursive_inputs import Inputs, RecursiveInputs
from .result_bodies import ResultBodies
from .signature_containers import named_projection
from .statements import statements
from .syntax import FUN_ARROWS, LOCAL_BINDINGS, outer_indices
from .type_terms import ARROWS, group_span, lambda_arrow, typed_binders


class BinderScope:
    """Resolve each parameter group before introducing those names to the next."""

    def __init__(self, props: PropNames, outer: Exports | None = None):
        self.props = props
        self.local: Exports = dict(outer or {})
        self.callbacks: dict[str, Signature] = {}

    def extend(self, earlier: list[Earlier], inferred: Exports | None = None) -> None:
        for names, typ in earlier:
            if typ:
                self.props.infer_proposition(typ, self.local)
            decl = self.props.binding(typ, self.local) if typ else Declaration(False)
            signature = callback_signature(typ, self.props, self.local)
            for name in names:
                self.local[name] = inferred.get(name, decl) if inferred and not typ else decl
                if signature:
                    self.callbacks[name] = signature
                else:
                    self.callbacks.pop(name, None)


class Callbacks(DirectCalls):
    def _declared(self) -> dict[str, Signature]:
        # Constraints such as [Decidable p] can infer an untyped p. They
        # cannot bring a typed parameter into scope before its declaration.
        n = self.n
        groups = binder_groups(self.t[n.parameters_start : n.parameters_end])
        declared = {name for names, _ in groups for name in names}
        typed = {name for names, typ in groups if typ for name in names}
        inferred = {k: d for k, d in n.binders.items() if k not in typed and d == Declaration(True)}
        scope = BinderScope(n.props, {k: d for k, d in inferred.items() if k not in declared})
        scope.extend(groups, inferred)
        return scope.callbacks

    def _parameters(self, header: list[Token], at: int, *, bare: bool = False) -> BinderScope:
        scope = BinderScope(self.n.scope_at(at), self.n.visible_types(header, at))
        if not bare:
            scope.extend(binder_groups(header))
            return scope
        earlier: list[Earlier] = []
        for name, typ in typed_binders(header, bare=True):
            if not earlier or earlier[-1].typ is not typ:
                earlier.append(Earlier([], typ))
            if name != "_":
                earlier[-1].names.append(canonical(name))
        scope.extend(earlier)
        return scope

    def _calls(
        self, first: int, end: int, shapes: dict[str, Signature], blocked: set[str] | None = None
    ) -> None:
        if not shapes:
            return
        shadowed = Shadows()
        if blocked:
            shadowed.active.update(dict.fromkeys(blocked, end))
        names = shapes.keys()
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            shadowed.advance(i)
            self.bindings.nested_parameters(i, names, shadowed.active)
            name = canonical(self.t[i].value)
            if name not in shapes or i < shadowed.active.get(name, 0):
                continue
            if (binder := self._binding_at(first, i)) is not None:
                shadowed.record(name, i, *self.shadow(binder, i, end))
            elif not self._alias(first, i, shapes[name]):
                self.apply_signature(first, i, end, shapes[name])

    def _statements(self, base: int) -> None:
        bindings = {}
        for i, block, start in statements(self.t, self.n.pairs, base):
            self.do_indent[i] = block.column
            if start:
                self.continuations.add(i)
                if self._word(i) in LOCAL_BINDINGS:
                    bindings[i] = block
                if self._word(i - 1) == "|":
                    self.fallbacks.add(i - 1)
        self.action_ends = {i: block.stop for i, block in bindings.items()}

    def _lambda(self, start: int) -> None:
        head = self.t[start + 1 : start + 97]
        j = lambda_arrow(head)
        if j is None:
            return
        arrow = start + j + 1
        signatures = self._parameters(head[:j], start, bare=True).callbacks
        methods = self.receivers(head[:j], start, bare=True)
        if signatures or methods:
            end = self._shadow_end(start, arrow, len(self.t))
            self._calls(arrow + 1, end, signatures)
            self.calls(arrow + 1, end, methods)

    def _inferred_calls(self, first: int, end: int, inputs: Inputs, local: Exports) -> None:
        """Align direct lambda parameters with the declaration's explicit input types."""
        if not inputs:
            return
        end = self.paths.expression_end(first, end)
        pending = [(first, end, inputs, local)]
        if self._word(first) == "|":
            # Equation patterns consume leading inputs before the
            # right-hand side can return another function.
            pending = [
                (i, j, inputs[k:], local)
                for i, j, k in self.paths.arms(first, end)
                if k < len(inputs)
            ]
        while pending and self.remaining > 0:
            start, stop, inputs, outer = pending.pop()
            for i, j, evidence in self.paths.lambdas(start, stop):
                args = [("_", [])] * evidence + inputs
                head = self.t[i + 1 : min(j, i + 97)]
                offset = lambda_arrow(head)
                if not offset:
                    continue
                params = lambda_binders(head[:offset])
                if not params or len(params) > len(args):
                    continue
                # Alternative binders can use different names for the same
                # domain. Keep each branch's dependencies in its own scope.
                visible = outer.copy()
                shapes = self._inferred_signatures(params, args, i, visible)
                body = i + offset + 2
                self._calls(body, j, shapes)
                self._inferred_methods(params, args, i, body, j)
                if len(params) < len(args):
                    pending.append((body, j, args[len(params) :], visible))

    def _inferred_methods(
        self, params: Inputs, args: Inputs, at: int, first: int, end: int
    ) -> None:
        """A bare lambda parameter can also supply the receiver for a method."""
        if not self.methods:
            return
        methods = {}
        seen = {"_"}
        for (name, explicit), (_, typ) in reversed(list(zip(params, args, strict=False))):
            if not explicit and canonical(name) not in seen:
                methods.update(self._receiver(name, typ, at))
            seen.add(canonical(name))
        self.calls(first, end, methods)

    def _inferred_signatures(
        self,
        params: list[tuple[str, list[Token]]],
        inputs: list[tuple[str, list[Token]]],
        at: int,
        visible: Exports,
    ) -> dict[str, Signature]:
        """Type dependencies use names in the signature. Calls use the lambda's names."""
        shapes = {}
        scope = self.n.scope_at(at)
        for (name, explicit), (formal, typ) in zip(params, inputs, strict=False):
            key = canonical(name)
            shapes.pop(key, None)
            if not explicit and key != "_" and (sig := callback_signature(typ, scope, visible)):
                shapes[key] = sig
            if formal != "_":
                visible[canonical(formal)] = scope.binding(typ, visible)
        return shapes

    def _parameter(self, start: int) -> str | None:
        """Recognize a grouped lambda with exactly one bare parameter."""
        if self._word(start) != "(" or self._word(start + 1) not in {"fun", "λ"}:
            return None
        name = self.t[start + 2]
        if name.kind != "ident" or name.value == "_" or self._word(start + 3) not in FUN_ARROWS:
            return None
        return canonical(name.value)

    def _applied_lambdas(self, base: int) -> None:
        """Pass the known signature of g into a direct (fun f => ...) g call."""
        if not self.passed:
            return
        for start, stop in self.n.pairs.items():
            signature = self.passed.get(stop + 1)
            if not signature or start < base or start + 4 >= stop:
                continue
            if (name := self._parameter(start)) is None:
                continue
            if not self._head(base, start) or self._new_line(
                stop + 1, self.t[stop].line, self._indent(start)
            ):
                continue
            self._calls(start + 4, stop, {name: signature})

    def _member(self, name: int, sep: int, end: int) -> None:
        """A local helper may bind a callback or a method receiver."""
        header = self.t[name + 1 : sep]
        colon = next((i for i in outer_indices(header) if header[i].value == ":"), len(header))
        scope = self._parameters(header[:colon], name)
        self._calls(sep, end, scope.callbacks)
        methods = self.receivers(header[:colon], name)
        arguments = self.n.helper_arguments(sep)
        for key in arguments:
            methods.update(self._methods(key, arguments, name))
        self.calls(sep, end, methods)
        if colon < len(header) and self._word(sep) == ":=":
            typ = header[colon + 1 :]
            inputs = domains(typ)
            if inputs:
                local = self.n.scope_at(name).helper_binders(
                    header[:colon], self.n.visible_types(header, name)
                )
                self._inferred_calls(sep + 1, end, inputs, local)

    def _recursive(self, start: int) -> None:
        """All members may introduce their own typed callback parameters."""
        group = self.bindings.groups[start]
        self.continuations.add(group[-1].end)
        self.initializers[start] = group[-1].end
        helpers = {}
        for member in group:
            sep = member.separator
            if sep is None:
                continue
            helpers.update(self._named(member.name, sep, member.end))
            if not member.proof:
                self._member(member.name, sep, member.end)
        if helpers:
            for member in group:
                if member.separator is not None and not member.proof:
                    params = self.bindings.parameters[member.name]
                    self._calls(member.separator, member.end, helpers, params)
            if start == self.bindings.where:
                self._calls(self.n.body, start, helpers)
            else:
                self._following(start, group[-1].end, helpers)

    def _closure(self, name: int, sep: int, end: int) -> dict[str, Signature]:
        """A direct lambda supplies the roles of an unannotated local function."""
        first, stop = group_span(self.t, self.n.pairs, sep + 1, end)
        if self._word(sep) != ":=" or first >= stop or self._word(first) not in {"fun", "λ"}:
            return {}
        head = self.t[first + 1 : min(first + 97, stop)]
        arrow = lambda_arrow(head)
        if not arrow or not (args := lambda_binders(head[:arrow])):
            return {}
        props = self.n.scope_at(first)
        slots, _ = local_inputs(props, args, self.n.visible_types(head[:arrow], name))
        if not any(p.proof is not None for p in slots):
            return {}
        return {canonical(self.t[name].value): Signature(slots)}

    def _named(self, name: int, sep: int, end: int) -> dict[str, Signature]:
        """An annotated local function can also be called directly."""
        if name >= sep or self.t[name].kind != "ident" or self._word(name) in {"_", "mut", "rec"}:
            return {}
        head = self.t[name + 1 : sep]
        if not head:
            return self._closure(name, sep, end)
        colon = next((i for i in outer_indices(head) if head[i].value == ":"), len(head))
        scope = self.n.scope_at(name)
        inputs = explicit_inputs(scope, head[:colon], self.n.visible_types(head, name))
        if inputs is None:
            return {}
        slots, local = inputs
        sig = callback_signature(head[colon + 1 :], scope, local, slots)
        return {canonical(self.t[name].value): sig} if sig else {}

    def _following(self, start: int, stop: int, helpers: dict[str, Signature]) -> None:
        if helpers:
            first, end = self.continuation(start, stop, len(self.t))
            self._calls(first, end, helpers)

    def _separator(self, name: int) -> int | None:
        head = self.t[name : name + 96]
        for j in outer_indices(head):
            word = head[j].value
            if word in LOCAL_BINDINGS:
                k = typed_assignment(head, j)
                return None if k is None else name + k
            if word in FUN_ARROWS or word in {";", "where"}:
                break
            if word in ASSIGNMENTS or word == "|":
                return name + j
        return None

    def _fields(self, name: int) -> None:
        """A field declaration can take callbacks. Its name is not a call."""
        if name >= len(self.t):
            return
        indent = self.t[name].column
        while name < len(self.t) and self.t[name].column == indent and self.t[name].kind == "ident":
            sep = self._separator(name)
            if sep is None:
                return
            stop = self.body_end(name, sep)
            if stop is None or stop <= sep:
                return
            self.bindings.index_parameters(name, sep, stop)
            self._member(name, sep, stop)
            name = stop

    def _helper_end(self, start: int, assign: int) -> int | None:
        """Reuse the inner initializer in `let x := let y := ...; value; ...`.

        Locals are visited backwards, so the first semicolon is already
        known. Skip only a complete inline binding. Indentation and the
        continuation still belong to the enclosing declaration.
        """
        first = assign + 1
        stop = self.initializers.get(first)
        if (
            stop is not None
            and self._word(assign) == ":="
            and self._word(first) in LOCAL_BINDINGS
            and self._word(stop) == ";"
            and self.t[first].line == self.t[stop].line
        ):
            return self.body_end(start, assign, resume=stop + 1)
        return self.body_end(start, assign)

    def _helper(self, start: int) -> None:
        if start in self.bindings.groups:
            self._recursive(start)
            return
        assign = self._separator(start + 1)
        if assign is not None and (end := self._helper_end(start, assign)) is not None:
            self.continuations.add(end)
            self.initializers[start] = end
            self.body_ends[start, assign] = end
            self._member(start + 1, assign, end)
            named = self._named(start + 1, assign, end) if self._word(assign) in {":=", "|"} else {}
            self.local(start, assign, named)

    def _local_scopes(self, base: int) -> None:
        self._statements(base)
        # Record the start of a let's continuation before checking outer
        # parameters. A callback can be invoked there with no punctuation.
        for i in reversed(range(base, len(self.t))):
            if self.remaining <= 0:
                return
            if self.t[i].value in {"fun", "λ"}:
                self._lambda(i)
            elif self.t[i].value in LOCAL_BINDINGS:
                self._helper(i)
        if self._word(base - 1) == "where":
            self._fields(base)
        for i, inputs in self.ascribed.items():
            if not self._alias(base, i, Signature(inputs)):
                self.apply_signature(base, i, len(self.t), Signature(inputs))

    def _functions(self, typ: list[Token]) -> None:
        base = self.n.body
        self.paths = ResultBodies(self.n, self.initializers.get, self.bindings)
        self._local_scopes(base)
        self._inferred_calls(base, self.bindings.where or len(self.t), domains(typ), self.n.binders)
        if self.methods:
            for first, end, inputs in RecursiveInputs(self.n).functions(typ):
                self._inferred_calls(first, end, inputs, self.n.binders)

    def _callback_source(self) -> bool:
        if any(v.inputs for v in self.n.binders.values()):
            return True
        return any(
            t.value in ARROWS
            or t.value in {"let", "have", "where", "∀", "forall", "fun", "λ", "[", "."}
            or named_projection(t)
            for t in self.t
        )

    def project(self, typ: list[Token], inherited: dict[str, Signature] | None = None) -> None:
        """Classify uses within an explicitly typed callback's own scope."""
        selected = self.selected()
        self._patterns(typ)
        if (
            not selected
            and not self.pattern_calls
            and not inherited
            and not self.ascribed
            and not self.methods
            and not self._callback_source()
        ):
            return
        base = self.n.body
        self._functions(typ)
        signatures = self._declared()
        if self.bindings.where is not None:
            # Trailing helpers scope over the entire body, including
            # continuations introduced earlier in the source.
            self._recursive(self.bindings.where)
            for name in self.bindings.local_names[self.bindings.where]:
                signatures.pop(name, None)
        if inherited:
            self._calls(base, len(self.t), inherited, self.bindings.where_names)
        self._calls(base, len(self.t), signatures)
        self.calls(base, len(self.t), selected, local=True)
        self._applied_lambdas(base)
        ComputedCalls(self).project()

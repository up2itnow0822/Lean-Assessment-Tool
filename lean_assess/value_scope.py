"""Carry named record values and their projections through result types."""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import replace

from .application_terms import Call, application
from .domain_names import DOMAIN_LIMIT
from .identifiers import canonical, first_component, parent_name
from .model import Token
from .names import Arity, Declaration, Exports, Parameters
from .notation import SCALAR_TYPES
from .open_scope import OpenScope
from .resolution import DATA
from .sequence_literals import PREFIXES, opener
from .syntax import outer_indices
from .type_arguments import matched_operands, result_operands, signature_of
from .type_terms import (
    OUTER_TYPE_OPERATORS,
    Binding,
    atoms,
    group_indices,
    matching_pairs,
    projection_name,
    result_heads,
    ungroup,
)

DATA_TYPES = DATA.union(SCALAR_TYPES)


def literal_type(scope: OpenScope, prefix: str) -> Declaration | None:
    if scope.notation.defines(prefix + "[]"):
        return None
    return Declaration(False, receiver_type="_root_." + PREFIXES.get(prefix, "List"))


def literal_receiver(scope: OpenScope, tokens: list[Token]) -> Declaration | None:
    """Only complete list, array and vector literals fix the receiver without a type."""
    term = ungroup(tokens)
    start = opener(term)
    if len(term) <= start or term[start].value != "[":
        return None
    if matching_pairs(term).get(start) != len(term) - 1:
        return None
    return literal_type(scope, term[0].value if start else "")


def _arguments(tokens: list[Token]) -> int | None:
    """Count atomic arguments without mistaking infix notation for a call."""
    pairs = matching_pairs(tokens)
    args = group_indices(tokens, pairs, 1, len(tokens))
    if any(i not in pairs and tokens[i].kind not in {"ident", "number"} for i in args):
        return None
    return len(args)


def whole_application(term: list[Token], decl: Declaration) -> bool:
    """A proof operand of a pipe, rewrite or tuple has a different result."""
    if len(term) == 1:
        return True
    count = _arguments(term)
    if count is None or decl.arity is None:
        return False
    if decl.arity.accepts(count):
        return True
    # A named input may fill an implicit slot. Only whole applications
    # reach here, so the other operands still count as positional inputs.
    return count >= decl.arity.required and _positional(term) <= decl.arity.total


def _positional(tokens: list[Token]) -> int:
    pairs = matching_pairs(tokens)
    return sum(
        not (tokens[i].value == "(" and pairs.get(i, i) > i + 3 and tokens[i + 2].value == ":=")
        for i in group_indices(tokens, pairs, 1, len(tokens))
    )


def complete_application(inputs: Parameters, args: list[list[Token]], explicit: bool) -> bool:
    """A named α adds an operand without filling an index. With @, a bound is required too."""
    pairs = list(matched_operands(inputs, args, explicit))
    if not inputs or len(pairs) != len(args):
        return False
    if explicit:
        return len(pairs) == len(inputs)
    required = sum(not (p.implicit or p.defaulted) for p in inputs)
    return sum(not (p.implicit or p.defaulted) for p, _ in pairs) == required


def _matching_family(alias: Declaration, target: Declaration) -> bool:
    return (alias.data_family and target.data_family) or (alias.predicate and target.predicate)


class ValueScope(OpenScope, ABC):
    """Operations a value reader needs from the enclosing type environment."""

    @abstractmethod
    def role(self, domain: list[Token], local: Exports) -> bool | None: ...

    @abstractmethod
    def binding(self, typ: list[Token], binders: Exports) -> Declaration: ...

    @abstractmethod
    def typed_value(
        self, typ: list[Token], local: Exports, header: list[Token] | None = None
    ) -> Declaration: ...

    @abstractmethod
    def binding_result(
        self, parts: Binding, binders: Exports | None, depth: int
    ) -> tuple[list[Token], Exports | None]: ...

    @abstractmethod
    def proposition(self, tokens: list[Token], binders: Exports | None = None) -> bool: ...

    def _outer_type(self, result: list[Token]) -> str:
        # Sum is still outermost in A × B ⊕ C. Another operator can make
        # the entire sum an input. Qualified and quoted names are atoms.
        if not any(t.value == "⊕" for t in result) or self.operator_override("⊕"):
            return ""
        simple = {"×", "⊕", "(", "{"}
        if all(t.value in simple or t.kind == "ident" or t.value.isdecimal() for t in result):
            return "_root_.Sum"
        return ""

    def _receiver(self, decl: Declaration, typ: list[Token]) -> Declaration:
        """Remember a nominal return type for a later field or method lookup."""
        if typ and not decl.predicate and (result := result_heads(typ)):
            if any(t.value == "×" or t.value in OUTER_TYPE_OPERATORS for t in result):
                return replace(decl, receiver_type=self._outer_type(result))
            # The borrow annotation on a parameter changes its calling convention.
            if len(result) > 2 and result[0].value == "@" and result[1].value == "&":
                result = result[2:]
            return replace(decl, receiver_type=self.nominal(canonical(result[0].value)))
        return decl

    def _identity_call(self, section: list[Token]) -> Call | None:
        if not 2 <= len(section) <= DOMAIN_LIMIT:
            return None
        # Check the callee after flattening parentheses and pipes. A bar
        # inside a custom operator need not be Lean's application syntax.
        if not any(t.value in {"id", "_root_.id"} or "«" in t.value for t in section):
            return None
        if self.notation.defines("|") and any(t.value == "|>" for t in section):
            return None
        call = application(section)
        if not call or call.name not in {"id", "_root_.id"}:
            return None
        return call

    def _identity(self, section: list[Token], binders: Exports | None) -> list[Token]:
        """Only a complete core identity preserves the sort of its argument."""
        if not (call := self._identity_call(section)):
            return []
        name = call.name
        if name == "id" and ((binders and name in binders) or self.section_variable(name)):
            return []
        if self.operation(name, binders) != "id" or not (signature := signature_of(name, None)):
            return []
        return next(result_operands(signature, call.args, call.explicit), [])

    def _family_alias(self, rhs: list[Token], decl: Declaration) -> Declaration:
        if len(rhs) > 96 or not (decl.data_family or decl.predicate):
            return decl
        term = ungroup(rhs)
        if len(term) != 1 or term[0].kind != "ident":
            return decl
        target = self.nominal(canonical(term[0].value))
        # A proof can be the receiver of a program that takes
        # further data arguments. Preserve the written type.
        if target in {"True", "False"} and not self.section_variable(target):
            target = "_root_." + target
        if target.startswith("_root_.") and _matching_family(decl, self._resolve(target)):
            return replace(decl, alias_of=target)
        return decl

    def _collection(
        self, body: list[Token], decl: Declaration, local: Exports | None
    ) -> Declaration:
        """Remember the nominal element type of a simple container or container alias."""
        if len(body) < 2 or len(body) > 96:
            return decl
        name = canonical(body[0].value)
        if name not in {"List", "Array", "Multiset", "Finset", "Set"}:
            return decl
        if (local and name in local) or self._visible(name) or _arguments(body) != 1:
            return decl
        item = ungroup(body[1:])
        if not item or item[0].kind != "ident":
            return decl
        key = self.nominal(canonical(item[0].value))
        return replace(decl, element_type=key) if key.startswith("_root_.") else decl

    def _membership(self, tokens: list[Token], local: Exports | None) -> Exports | None:
        """Resolve ∀ x ∈ items, x.property using the container's known element type."""
        if len(tokens) < 6 or tokens[0].value not in {"∀", "forall"}:
            return local
        if tokens[2].value != "∈" or tokens[4].value != ",":
            return local
        if tokens[1].kind != "ident" or tokens[3].kind != "ident":
            return local
        container = self._head(canonical(tokens[3].value), local)
        item = container.element_type
        if not item and container.receiver_type:
            item = self._resolve(container.receiver_type).element_type
        bound = (local or {}).copy()
        bound[canonical(tokens[1].value)] = Declaration(False, receiver_type=item)
        return bound

    def _record_value(self, name: str) -> Declaration:
        """Find the longest named value before following its fields."""
        prefix = parent_name(name)
        for _ in range(12):
            if not prefix or prefix == "_root_":
                break
            if owner := self._find(prefix, None):
                if owner.receiver_type and (owner.arity is None or owner.arity.accepts(0)):
                    return self._project(owner, name[len(prefix) + 1 :])
                break
            prefix = parent_name(prefix)
        return Declaration(False)

    def _group_owner(self, group: list[Token], binders: Exports | None) -> Declaration | None:
        """A list literal and a written ascription both identify the owner."""
        if receiver := literal_receiver(self, group):
            return receiver
        if group[0].value != "(":
            return None
        term = ungroup(group)
        if colon := next((i for i in outer_indices(term) if term[i].value == ":"), None):
            return self._receiver(Declaration(False), term[colon + 1 :])
        if term and term[0].kind == "ident":
            return self._head(projection_name(term), binders)
        return None

    def _method_result(self, section: list[Token], binders: Exports | None) -> bool | None:
        """Recognize a test on a complete grouped receiver in a type."""
        if section[0].value not in {"(", "[", *PREFIXES}:
            return None
        start = opener(section)
        end = matching_pairs(section).get(start, len(section)) + 1
        if end >= len(section):
            return None
        pipe = section[end].value == "|>" and not self.notation.defines("|")
        dot = end + int(pipe)
        if dot + 1 >= len(section) or section[dot].value != ".":
            return None
        # Only the outermost call decides the sort. A grouped method can
        # supply the input to a later predicate or data family.
        if any(i > dot and section[i].value == "|>" for i in outer_indices(section)):
            return None
        receiver = self._group_owner(section[:end], binders)
        if not receiver:
            return False
        field = projection_name(section[dot + 1 :])
        return self._project(receiver, field).predicate

    def proof_alias(self, rhs: list[Token], local: Exports) -> bool:
        """Recognize a proof by its type, regardless of how its name is spelled."""
        if len(rhs) > 96:
            return False
        term = ungroup(rhs)
        if len(term) == 2 and term[0].value == "@":
            term = term[1:]
        if not term or term[0].kind != "ident":
            return False
        name = canonical(term[0].value)
        if len(term) == 1 and name not in local and (bound := self.section_variable(name)):
            return bound.proof is True
        decl = self._head(name, local)
        return decl.witness and whole_application(term, decl)

    def proof_constant(self, name: str, local: Exports) -> bool:
        """A known proof spelling is only a fallback after lexical lookup."""
        if name in local:
            return local[name].witness
        if bound := self.section_variable(name):
            return bound.proof is True
        first = first_component(name)
        if first in local or self.section_variable(first) or name in self.recursive:
            return False
        decl = self._find(name, None)
        return decl is None or decl.witness

    def _head(self, name: str, binders: Exports | None, supplied: int | None = None) -> Declaration:
        if binders and name in binders:
            return binders[name]
        first = first_component(name)
        if first != name:
            source = binders.get(first) if binders else None
            if not source and (bound := self.section_variable(first)):
                source = bound.declaration
            if source:
                return self._project(source, name[len(first) + 1 :])
            if declared := self._find(name, supplied):
                return declared
            return self._record_value(name)
        return self._resolve(name, supplied)

    def _call_head(
        self, section: list[Token], tail: list[str], binders: Exports | None
    ) -> Declaration:
        # A dot call may have supplied the receiver. For ordinary calls,
        # use arity to distinguish opened data types and predicates.
        name = projection_name(section[1:] if tail[0] == "@" and len(tail) > 1 else section)
        supplied = None if tail[0] == "@" or "." in tail else len(tail) - 1
        return self._head(name, binders, supplied)

    def _data_application(self, term: list[Token], local: Exports) -> bool:
        """A known type family must receive the arguments in its declaration."""
        if not term or len(term) > 96 or term[0].kind != "ident":
            return False
        decl = self._head(canonical(term[0].value), local)
        if len(term) == 1 and decl.receiver_type.removeprefix("_root_.") == "Type":
            return True
        if not decl.data_family or not decl.arity:
            return False
        count = _arguments(term)
        return count is not None and decl.arity.accepts(count)

    def _unapplied(self, tokens: list[Token], local: Exports | None) -> Arity | None:
        """Aliases and relation arguments may pass the predicate function itself."""
        arg = ungroup(tokens)
        if len(arg) != 1 or arg[0].kind != "ident":
            return None
        name = canonical(arg[0].value)
        # A method reference already supplies the receiver.
        decl = local.get(name) if local and first_component(name) in local else self._resolve(name)
        if decl and decl.predicate and decl.arity and decl.arity.required:
            return decl.arity
        return None

    def core_witness(self, name: str, local: Exports) -> Declaration | None:
        """Recognize the standard True constructor only after lexical lookup."""
        if name.removeprefix("_root_.") not in {"trivial", "True.intro"}:
            return None
        if (
            name in local
            or self.section_variable(name)
            or self._find(name, None)
            or not self.proof_constant(name, local)
        ):
            return None
        return Declaration(False, receiver_type="_root_.True", witness=True, arity=Arity(0, 0))

    def _updated(self, body: list[Token], local: Exports | None, count: int, explicit: bool) -> str:
        """Only a complete application of a type-preserving method returns its owner."""
        name = canonical(body[0].value)
        if "." not in name and not self.may_have_inputs(name):
            return ""
        target = self._head(name, local, count)
        if not target.updated_type:
            return ""
        inputs = self.call(name, local or {})
        return (
            target.updated_type if complete_application(inputs, atoms(body)[1:], explicit) else ""
        )

    def _alias_inputs(
        self, rhs: list[Token], local: Exports | None
    ) -> tuple[Arity | None, bool, str]:
        """An abbreviation of List takes a type. An abbreviation of List Nat does not."""
        if len(rhs) > 96:
            return None, False, ""
        body = ungroup(rhs)
        explicit = bool(body and body[0].value == "@")
        if explicit:
            body = body[1:]
        if not body or body[0].kind != "ident":
            return None, False, ""
        args = _arguments(body)
        if args is None:
            return None, False, ""
        if owner := self._updated(body, local, args, explicit):
            return Arity(0, 0), False, owner
        if explicit:
            return None, False, ""
        return self._ordinary_alias(body, local, args)

    def _ordinary_alias(
        self, body: list[Token], local: Exports | None, args: int
    ) -> tuple[Arity | None, bool, str]:
        name = canonical(body[0].value)
        if not args and (proof := self.core_witness(name, local or {})):
            return proof.arity, False, proof.receiver_type
        # A method reference already supplies the receiver.
        if local and first_component(name) in local and name not in local:
            return None, False, ""
        target = self._head(name, local, args)
        return self._alias_result(target, body, args)

    def _alias_result(
        self, target: Declaration, body: list[Token], args: int
    ) -> tuple[Arity | None, bool, str]:
        if target.receiver_type and args and target.arity == Arity(0, 0):
            # A generated value can have named implicit parameters, e.g. (defs := …).
            args = _positional(body)
        arity = target.arity.applied(args) if target.arity else None
        if not args or (arity is not None and arity.accepts(0)):
            return arity, target.data_family, target.receiver_type
        return arity, target.data_family, ""

    def _applied_test(self, fn: list[Token], binders: Exports | None) -> bool:
        """A composition or pipe supplies the final explicit argument."""
        fn = ungroup(fn)
        if not fn or fn[0].kind != "ident":
            return False
        args = _arguments(fn)
        if args is None:
            return False
        name = canonical(fn[0].value)
        count = args + 1
        head = self._head(name, binders, count)
        if not head.predicate:
            return False
        # Field notation may have already supplied the receiver.
        return "." in name or not head.arity or head.arity.accepts(count)

    def _pipeline(
        self, tokens: list[Token], tail: list[str], binders: Exports | None
    ) -> bool | None:
        if len(tokens) > 128:
            return None
        if "|>" in tail and not self.notation.defines("|"):
            for i in reversed(list(outer_indices(tokens))):
                if tokens[i].value == "|>":
                    return self._applied_test(tokens[i + 1 :], binders)
            return None
        if len(tail) != 2 or tail[0] != "(":
            return None
        return self._composition(tokens, binders)

    def _composition(self, tokens: list[Token], binders: Exports | None) -> bool | None:
        if not any(t.value == "∘" for t in tokens):
            return None
        end = matching_pairs(tokens).get(0)
        if not end or self.notation.defines("∘"):
            return None
        chain = tokens[1:end]
        for i in outer_indices(chain):
            if chain[i].value == "∘" and i + 1 < len(chain):
                return self._applied_test(chain[:i], binders)
        return None

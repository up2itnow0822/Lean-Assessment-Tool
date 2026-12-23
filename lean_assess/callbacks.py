"""Read proof arguments of explicit, directly called function parameters."""

from __future__ import annotations

from .identifiers import canonical
from .local_scopes import LocalScopes
from .model import Token
from .records import Projection
from .resolution import DATA
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import ARROWS, codomain, typed_binders

# A name passed to a function is not an application head. In "map f xs",
# for example, xs belongs to map even if the parameter f expects a proof.
HEAD = {"(", "⟨", "[", ",", ";", ":=", "=>", "return", "exact", "then", "else", "<|", "←"}
HEAD |= {"+", "-", "*", "/", "%", "++", "==", "!=", "&&", "||", ">", "<", "≥", "≤"}
STOP = {"by", "do", "if", "then", "else", "fun", "λ", "match", "with", "let", "have"}
Slots = tuple[bool | None, ...]


class Callbacks(LocalScopes):
    def __init__(self, projection: Projection):
        super().__init__(projection)
        self.continuations: set[int] = set()

    def _role(self, domain: list[Token], at: int) -> bool | None:
        if self.n.scope_at(at).proposition(domain, self.n.binders):
            return True
        result = codomain(domain)
        return False if result and result[0] in DATA else None

    def _slots(self, typ: list[Token], at: int) -> Slots:
        """Only use ordinary arrows. Leave implicit and dependent calls to Lean."""
        if len(typ) > 96 or any(t.value in {"∀", "forall", "⦃", "{"} for t in typ):
            return ()
        fields = []
        first = 0
        for j in outer_indices(typ):
            if typ[j].value not in ARROWS:
                continue
            domain = typ[first:j]
            if not domain or any(t.value == ":" for t in domain):
                return ()
            fields.append(self._role(domain, at))
            first = j + 1
        return tuple(fields) if any(role is not None for role in fields) else ()

    def _signatures(self, header: list[Token], at: int) -> dict[str, Slots]:
        callbacks = {}
        previous = None
        slots: Slots = ()
        for name, typ in typed_binders(header):
            if typ is not previous:
                slots = self._slots(typ, at)
                previous = typ
            if slots and name != "_":
                callbacks[canonical(name)] = slots
        return callbacks

    def _limit(self, first: int, end: int) -> int:
        if first >= end or self.t[first].value in STOP:
            return first
        if first in self.n.pairs:
            if self._word(first + 2) == ":=":  # named argument
                return first
            close = self.n.pairs[first]
            return close + 1 if close < end else first
        if self.t[first].kind in {"ident", "literal", "number"}:
            return first + 1
        return first

    def _apply(self, i: int, end: int, slots: Slots) -> None:
        previous = self.t[i - 1]
        for proof in slots:
            stop = self._limit(i, end)
            if i == stop:
                return
            t = self.t[i]
            if t.line > previous.line and t.column <= previous.column:
                return
            if proof is not None:
                self.n.argument(i, stop, proof)
            i = stop

    def _calls(self, first: int, end: int, shapes: dict[str, Slots]) -> None:
        if not shapes:
            return
        shadowed: dict[str, int] = {}
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            name = canonical(self.t[i].value)
            if name not in shapes or i < shadowed.get(name, 0):
                continue
            if (binder := self._binding_at(first, i)) is not None:
                shadowed[name] = self._shadow_end(binder, i, end)
            elif i == first or i in self.continuations or self._word(i - 1) in HEAD:
                self._apply(i + 1, end, shapes[name])

    def _lambda(self, start: int) -> None:
        head = self.t[start + 1 : start + 97]
        j = next((k for k in outer_indices(head) if head[k].value in {"=>", "|", ";"}), None)
        if j is None or head[j].value != "=>":
            return
        arrow = start + j + 1
        if signatures := self._signatures(head[:j], start):
            end = self._shadow_end(start, arrow, len(self.t))
            self._calls(arrow + 1, end, signatures)

    def _helper(self, start: int) -> None:
        head = self.t[start + 1 : start + 97]
        for j in outer_indices(head):
            word = head[j].value
            if word in LOCAL_BINDINGS or word in {";", "|", "=>"}:
                return
            if word != ":=":
                continue
            assign = start + j + 1
            if (end := self.body_end(start, assign)) is not None:
                self.continuations.add(end)
                self._calls(assign + 1, end, self._signatures(head[:j], start))
            return

    def project(self) -> None:
        """Classify uses within an explicitly typed callback's own scope."""
        if not any(t.value in ARROWS for t in self.t):
            return
        base = self.n.body
        # Record the start of a let's continuation before checking outer
        # parameters. A callback can be invoked there with no punctuation.
        for i in reversed(range(base, len(self.t))):
            if self.remaining <= 0:
                return
            if self.t[i].value in {"fun", "λ"}:
                self._lambda(i)
            elif self.t[i].value in LOCAL_BINDINGS:
                self._helper(i)
        self._calls(base, len(self.t), self._signatures(self.t[:base], base))

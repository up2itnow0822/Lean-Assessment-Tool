"""Read proof arguments of explicit, directly called function parameters."""

from __future__ import annotations

from .identifiers import canonical
from .lexer import CLOSE
from .local_scopes import ASSIGNMENTS, LocalScopes, Shadows
from .model import Token
from .records import Projection
from .resolution import DATA
from .syntax import LOCAL_BINDINGS, outer_indices
from .type_terms import ARROWS, codomain, matching_pairs, typed_binders

# A name passed to a function is not an application head. In "map f xs",
# for example, xs belongs to map even if the parameter f expects a proof.
HEAD = {"(", "⟨", "[", ",", ";", ":=", "=>", "return", "exact", "then", "else", "<|", "←"}
HEAD |= {"+", "-", "*", "/", "%", "++", "==", "!=", "&&", "||", ">", "<", "≥", "≤"}
HEAD |= {"if", "bif", "unless", "match", "match?", "from", "while", "in", "do", "refine"}
HEAD |= {"<-", "|>", "$", "!", "¬", "=", "≠", ">=", "<=", "∧", "∨", "∈", "::"}
STOP = {"by", "do", "if", "then", "else", "fun", "λ", "match", "with", "let", "have"}
Slots = tuple[bool | None, ...]


def domains(typ: list[Token]) -> list[list[Token]]:
    """Split a right-associative arrow spine, keeping each domain intact."""
    if len(typ) > 96 or any(t.value in {"∀", "forall", "⦃", "{", ":"} for t in typ):
        return []
    pairs = matching_pairs(typ)
    fields = []
    first, end = 0, len(typ)
    while first < end:
        if typ[first].value == "(" and pairs.get(first) == end - 1:
            first += 1
            end -= 1
            continue
        i = first
        while i < end and typ[i].value not in ARROWS:
            i = pairs.get(i, i) + 1
        if i == first or i + 1 == end:
            return []
        if i == end:
            break
        fields.append(typ[first:i])
        first = i + 1
    return fields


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
        fields = tuple(self._role(domain, at) for domain in domains(typ))
        return fields if any(role is not None for role in fields) else ()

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
            else:
                callbacks.pop(canonical(name), None)
        return callbacks

    def _limit(self, first: int, end: int) -> int:
        if first >= end or self.t[first].value in STOP:
            return first
        if first in self.n.pairs:
            if self._word(first + 2) == ":=":  # named argument
                return first
            close = self.n.pairs[first]
            return self._postfix(close + 1, end) if close < end else first
        if self.t[first].kind in {"ident", "literal", "number"}:
            return self._postfix(first + 1, end)
        if self.t[first].value == "." and first + 1 < end and self.t[first + 1].kind == "ident":
            return self._postfix(first + 2, end)
        return first

    def _postfix(self, stop: int, end: int) -> int:
        """A projection or subscript completes the current argument."""
        while stop < end and self.t[stop].start == self.t[stop - 1].end:
            if (
                self._word(stop) == "."
                and stop + 1 < end
                and self.t[stop + 1].kind in {"ident", "number"}
            ):
                stop += 2
            elif self._word(stop) == "[" and self.n.pairs.get(stop, end) < end:
                stop = self.n.pairs[stop] + 1
                if stop < end and self._word(stop) in {"?", "!"}:
                    stop += 1
            else:
                break
        return stop

    def _head(self, first: int, i: int) -> bool:
        if i > first and self._word(i - 1) == "@":
            i -= 1
        if i == first or i in self.continuations or self._word(i - 1) in HEAD:
            return True
        # "if h : cond" and "match h : discr" introduce a label.
        return self._word(i - 1) == ":" and self._word(i - 3) in {
            "if",
            "match",
            "while",
            "unless",
            ",",
        }

    def _unwrap(self, first: int, left: int, i: int) -> tuple[int, int]:
        # In "(f p) x", x belongs to f. In "use (f p) x" it belongs
        # to use. Only unwrap an expression in a function position.
        while left > first and self.n.pairs.get(left - 1) == i and self._word(left - 1) == "(":
            left -= 1
            i += 1
            if not self._head(first, left):
                return left, len(self.t)
        return left, i

    def _apply(self, first: int, name: int, end: int, slots: Slots) -> None:
        head = self.t[name]
        indent = self._indent(name)
        i = name + 1
        left = name - int(name > first and self._word(name - 1) == "@")
        for proof in slots:
            left, i = self._unwrap(first, left, i)
            last = self._word(i) in {"<|", "$"}
            i += int(last)
            stop = self._limit(i, end)
            if i == stop:
                return
            t = self.t[i]
            if t.line > head.line and (i in self.continuations or t.column <= indent):
                return
            if proof is not None:
                self.n.argument(i, stop, proof)
            if last:
                return
            i = stop

    def _calls(self, first: int, end: int, shapes: dict[str, Slots]) -> None:
        if not shapes:
            return
        shadowed = Shadows()
        for i in range(first, end):
            self.remaining -= 1
            if self.remaining < 0:
                return
            shadowed.advance(i)
            name = canonical(self.t[i].value)
            if name not in shapes or i < shadowed.active.get(name, 0):
                continue
            if (binder := self._binding_at(first, i)) is not None:
                shadowed.record(name, i, *self.shadow(binder, i, end))
            elif self._head(first, i):
                self._apply(first, i, end, shapes[name])

    def _statements(self, base: int) -> None:
        """Find aligned statements in do blocks, respecting nested delimiters."""
        blocks: list[tuple[int, int]] = []
        depth = 0
        for i in range(base, len(self.t)):
            t = self.t[i]
            depth -= int(t.value in CLOSE)
            newline = i > base and t.line > self.t[i - 1].line
            while blocks and (depth < blocks[-1][0] or newline and t.column < blocks[-1][1]):
                blocks.pop()
            if self._word(i - 1) == "do" and t.value != "{":
                blocks.append((depth, t.column))
            elif newline and blocks and blocks[-1] == (depth, t.column):
                self.continuations.add(i)
            depth += int(i in self.n.pairs)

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
            if word not in ASSIGNMENTS:
                continue
            assign = start + j + 1
            if (end := self.body_end(start, assign)) is not None:
                self.continuations.add(end)
                self.initializers[start] = end
                self._calls(assign + 1, end, self._signatures(head[:j], start))
            return

    def project(self) -> None:
        """Classify uses within an explicitly typed callback's own scope."""
        if not any(t.value in ARROWS for t in self.t):
            return
        base = self.n.body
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
        self._calls(base, len(self.t), self._signatures(self.t[:base], base))

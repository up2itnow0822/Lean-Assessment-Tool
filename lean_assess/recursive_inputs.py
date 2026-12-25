"""Use a fully supplied recursive signature to type its anonymous functions."""

from __future__ import annotations

from collections.abc import Iterator

from .atoms import atom_end
from .identifiers import canonical
from .input_roles import domains
from .local_scopes import LocalScopes
from .model import Span, Token
from .type_terms import lambda_arrow, result_forms, ungroup

Inputs = list[tuple[str, list[Token]]]
Function = tuple[int, int, Inputs]


def _payload(typ: list[Token]) -> list[Token]:
    """A direct Option result types the some branch of Option.casesOn."""
    forms = list(result_forms(typ))
    if len(forms) != 1:
        return []
    section, tail = forms[0]
    if len(tail) != 2 or tail[0] not in {"Option", "_root_.Option"}:
        return []
    return ungroup(section[1:])


class RecursiveInputs(LocalScopes):
    def _uses(self) -> list[int]:
        # Plain def f : ... only. A named argument or another declaration
        # of f anywhere in the body makes this inference ambiguous.
        if self._word(0) != "def" or self._word(2) != ":":
            return []
        name = canonical(self._word(1))
        uses = []
        for i in range(self.n.body, len(self.t)):
            if self.t[i].kind != "ident" or canonical(self._word(i)) != name:
                continue
            if self._word(i - 1) != "@":
                return []
            uses.append(i)
        return uses

    def _arguments(self, i: int, count: int) -> list[Span]:
        args = []
        for _ in range(count):
            self.remaining -= 1
            if self.remaining <= 0:
                return []
            if self._word(i) == "(" and self._word(i + 2) == ":=":
                return []
            stop = atom_end(self.n, i, len(self.t))
            if stop <= i:
                return []
            args.append((i, stop))
            i = stop
        return args

    def _some(self, name: int, stop: int, payload: list[Token]) -> Iterator[Function]:
        if not payload or self.n.pairs.get(name - 2) != stop:
            return
        if self._word(name - 3) not in {"Option.casesOn", "_root_.Option.casesOn"}:
            return
        if self.n.scope_at(name).nominal("Option") != "_root_.Option":
            return
        first = atom_end(self.n, stop + 1, len(self.t))
        if first <= stop + 1 or self._word(first) not in {"fun", "λ"}:
            return
        arrow = lambda_arrow(self.t[first + 1 : first + 97])
        if arrow:
            end = self._shadow_end(first, first + arrow + 1, len(self.t))
            yield first, end, [("_", payload)]

    def functions(self, typ: list[Token]) -> Iterator[Function]:
        """Use the actual order of parameters, including implicit arguments."""
        uses = self._uses()
        if not uses or not (inputs := domains(typ, include_implicit=True)):
            return
        payload = _payload(typ)
        for i in uses:
            args = self._arguments(i + 1, len(inputs))
            if not args:
                continue
            for (first, end), (_, domain) in zip(args, inputs, strict=True):
                if self._word(first) == "(" and self._word(first + 1) in {"fun", "λ"}:
                    yield first, end, domains(domain)
            yield from self._some(i, args[-1][1], payload)

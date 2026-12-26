"""Match tactic applications to the fields of an explicitly written pair."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .delayed import FOCUS, REFINES, SOLVE, Boundary, Goals, Steps
from .identifiers import canonical
from .model import Span, Token
from .names import Parameters
from .pair_fields import Pair, project_pair
from .record_calls import ReturnedLocals
from .recursive_layout import term_break
from .signature_terms import tactic_result
from .syntax import outer_indices
from .type_terms import ungroup


class Field(NamedTuple):
    layout: Pair | None
    proof: bool = False


def _goals(layout: Pair) -> dict[str, Field]:
    if layout.property:
        # Lean's constructor solves independent goals first. The
        # property depends on the metavariable for the actual value.
        return {"property": Field(None, True), "val": Field(layout.first, layout.first_proof)}
    return {
        "fst": Field(layout.first, layout.first_proof),
        "snd": Field(layout.second, layout.second_proof),
    }


class PairSteps(Steps):
    def _actions(self, first: int, end: int) -> Iterator[Span]:
        for i, j in self._steps(first, end):
            if self._word(i) not in {
                "let",
                "have",
                "skip",
                "intro",
                "intros",
                "rintro",
                "rename_i",
            }:
                yield i, j

    def project(self, first: int, end: int, layout: Pair | None) -> None:
        """A constructor opens one goal per field. A refine can open more."""
        actions = self._actions(first, end)
        current = next(actions, None)
        if not current:
            return
        i, j = current
        if layout and self._word(i) == "constructor" and j == i + 1:
            self._constructor(actions, layout, self._word(j) == "<;>")
        elif layout and self._word(i) in {"cases", "rcases", "induction", "split", "by_cases"}:
            self._branches(actions, layout)
        else:
            self._assigned_pair(i, j, layout)

    def _branches(self, actions: Iterator[Span], layout: Pair) -> None:
        """Case tactics keep the result type in each independent alternative."""
        for i, j in actions:
            word = self._word(i)
            if word == "·":
                self.project(i + 1, j, layout)
            elif word in {"case", "case'", "next"}:
                start = next((k + 1 for k in range(i + 1, j) if self._word(k) == "=>"), j)
                self.project(start, j, layout)
            elif word in REFINES | {"exact"}:
                self._assigned_pair(i, j, layout)
                if not self._complete(i, j, actions, False):
                    return
            else:
                return

    def _shared(self, i: int, j: int, layout: Pair) -> None:
        """Only a proof position common to both fields can be excluded."""
        if self._word(i) == "all_goals":
            i += 1
        common = None
        if layout.first and layout.second:
            common = layout.first if layout.first == layout.second else Pair()
        self._assigned_pair(i, j, common)

    def _focus(self, i: int, j: int, pending: dict[str, Field]) -> tuple[int, str]:
        word = self._word(i)
        if word in {"case", "case'"} and self._word(i + 2) == "=>":
            label = canonical(self._word(i + 1))
            return i + 3, "property" if label == "isLt" else label
        if word in REFINES | {"·", "exact"}:
            return i + int(word == "·"), next(iter(pending))
        return j, ""

    def _constructor(self, actions: Iterator[Span], layout: Pair, shared: bool) -> None:
        pending = _goals(layout)
        for i, j in actions:
            if shared or self._word(i) == "all_goals":
                self._shared(i, j, layout)
                return
            first, label = self._focus(i, j, pending)
            if first >= j or label not in pending:
                return
            child, proof = pending.pop(label)
            if proof:
                self.n.hide(i, j)
            elif first != i:
                self.project(first, j, child)
            else:
                self._assigned_pair(first, j, child)
            if not pending or not self._complete(i, j, actions, proof):
                return

    def _complete(self, i: int, j: int, actions: Iterator[Span], proof: bool) -> bool:
        """Resume the next field only after known steps finish the current one."""
        if self._word(i) not in REFINES:
            return True
        holes = sum(1 for _ in self._placeholders(i + 1, j, self._word(i) == "refine'"))
        if self._word(j) == "<;>":
            holes = 1
        for _ in range(holes):
            step = next(actions, None)
            if not step or self._word(step[0]) not in FOCUS | SOLVE:
                return False
            if proof:
                self.n.hide(*step)
        return self.remaining >= 0

    def _assigned_pair(self, first: int, end: int, layout: Pair | None) -> None:
        """A wrapped pipeline or projection still belongs to the assigned term."""
        if self._word(first) not in REFINES | {"exact"} or first + 1 >= end:
            return
        self.n.argument(first + 1, end, False)
        if not layout:
            return
        if (
            end < len(self.t)
            and self.t[end].line > self.t[end - 1].line
            and not Boundary(False).ends(self.t[end], self._word(end - 1))
            and (self._word(end) == "." or not term_break(self.t, end))
        ):
            return
        project_pair(self.n, first + 1, end, layout)


class LocalSteps(Steps):
    """Follow supplying terms while each closing tactic has a known goal."""

    def __init__(self, calls: ReturnedLocals):
        super().__init__(calls.n)
        self.calls = calls
        self.assumptions: set[int] = set()
        self.trials: set[int] = set()

    def _inside(self, i: int, j: int) -> Span:
        if self._word(i) == "·":
            i += 1
        if self._word(i) in {"case", "case'"} and self._word(i + 2) == "=>":
            i += 3
        if self._word(i) == "{" and self.n.pairs.get(i) == j - 1:
            i, j = i + 1, j - 1
        return i, j

    def _close(self, i: int, j: int, proof: bool) -> list[list[Token]]:
        i, j = self._inside(i, j)
        word = self._word(i)
        if word in {"exact", "apply", "refine", "refine'"} and i + 1 < j:
            return [self.t[i + 1 : j]]
        if proof and word == "assumption" and i + 1 == j:
            self.assumptions.add(i)
            return [self.t[i:j]]
        if proof and word in {"first", "solve"}:
            return self._choice(i, j)
        return []

    def _choice(self, first: int, end: int) -> list[list[Token]]:
        """Only a leading attempt to supply a single local can identify a delayed proof."""
        if self._word(first + 1) != "|" or self._word(first + 2) != "exact":
            return []
        branch = self.t[first + 3 : end]
        stop = next((i for i in outer_indices(branch) if branch[i].value == "|"), len(branch))
        value = ungroup(branch[:stop])
        if len(value) != 1 or value[0].kind != "ident":
            return []
        self.trials.add(self.calls.index[value[0].start])
        return [value]

    def forwarded(self, term: list[Token]) -> list[Token]:
        """Read 'by apply f; exact h' as one unary call before testing its role."""
        first, end = self.calls.sources.products.span(term)
        steps = list(self._steps(first + 1, end))
        if len(steps) != 2:
            return []
        (i, j), (k, stop) = steps
        if self._word(i) != "apply" or j != i + 2 or self._word(k) != "exact":
            return []
        value = ungroup(self.t[k + 1 : stop])
        return self.calls.unary([self.t[i + 1], *value]) if len(value) == 1 else []

    def _separate(self, pending: Parameters, steps: list[Span]) -> list[list[Token]]:
        """Independent premises can be filled in order or by their unique labels."""
        if len(steps) != len(pending) or any(p.depends_on or p.defaulted for p in pending):
            return []
        goals = Goals([(p.name, p.proof) for p in pending])
        targets = []
        for i, j in steps:
            role = goals.select(self._word(i), self._word(i + 1))
            first, _ = self._inside(i, j)
            if role is None or self._word(first) not in SOLVE or self._word(j) == "<;>":
                return []
            if role:
                targets.extend(self._close(i, j, True))
        return targets

    def results(self, term: list[Token], proof: bool) -> list[list[Token]]:
        if body := tactic_result(term):
            return [body[1]]
        if not 2 <= len(term) <= 96:
            return []
        first, end = self.calls.sources.products.span(term)
        first += 1
        if self._word(first) == "{" and self.n.pairs.get(first) == end - 1:
            first, end = first + 1, end - 1
        return self._sequence(first, end, proof)

    def _sequence(self, first: int, end: int, proof: bool) -> list[list[Token]]:
        targets = []
        steps = self._steps(first, end)
        for i, j in steps:
            if j == end:
                return targets + self._close(i, j, proof)
            if self._word(i) == "skip" and i + 1 == j:
                continue
            if not proof or self._word(i) != "apply":
                break
            result = self.calls.applied(self.t[i + 1 : j])
            if not result:
                break
            targets.extend(result.proofs)
            if any(p.implicit for p in result.pending):
                break
            if len(result.pending) != 1:
                return targets + self._separate(result.pending, list(steps))
            if not result.pending[0].proof:
                break
        return targets

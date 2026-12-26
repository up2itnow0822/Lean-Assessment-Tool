"""Match tactic applications to the fields of an explicitly written pair."""

from __future__ import annotations

from collections.abc import Iterator
from typing import NamedTuple

from .delayed import FOCUS, REFINES, SOLVE, Boundary, Steps
from .identifiers import canonical
from .model import Span
from .pair_fields import Pair, project_pair
from .recursive_layout import term_break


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

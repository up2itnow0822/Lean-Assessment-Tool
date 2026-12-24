"""Scope regressions for proof helpers, grouped calls and aligned sequences."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source

HELPERS = """/-- A list of readings and an invariant on the elements. -/
class Sample where
  valid (n : Nat) : True := by trivial
  count (n : Nat) : Nat := sorry
/-- A local helper takes precedence over the parameter. -/
def localValue (step : Nat → True) : Nat :=
  step sorry
where
  step (n : Nat) : Nat := n + 1
/-- Refer to a later helper with a different type. -/
def laterValue (step : True → Nat) : Nat :=
  read 2
where
  read (n : Nat) : Nat := n + step sorry
  step (n : Nat) : Nat := n + 1
/-- The first action shares a line with the block opener. -/
def operate (check : True → Id Unit) (cert : Nat → True) : Nat :=
  Id.run do check <| cert 1
            return sorry
/-- Parentheses enclose a partially applied proof function. -/
def reapply (cert : Nat → Nat → True) (read : Nat → True → Nat) : Nat :=
  let proofMarkerA := sorry |> ((cert 4)); read sorry proofMarkerA
/-- The final helper is a proof. -/
def supplied (k : Nat → True → Nat) : Nat :=
  k sorry (proofMarkerB sorry)
where
  proofMarkerB (x : Nat) : True := sorry
/-- The first helper is a proof. -/
def adjacentValue (k : Nat → True → Nat) : Nat :=
  upload 1
where
  proofMarkerC (x : Nat) : True := sorry
  upload (i : Nat) := k sorry (proofMarkerC i)
/-- Grouped calls with a missing proof alone should stay clean. -/
def complete (cert : Nat → True) (k : Nat → True → Nat) : Nat :=
  let proofMarkerD := sorry |> (cert)
  k 2 proofMarkerD
"""
POSITIONS = [(4, 28), (7, 8), (14, 36), (19, 20), (22, 49), (25, 5), (33, 25)]

TRANSPORT = """/-- Substitute a local equality without changing the computation. -/
def substitute (a b : Nat) (h : a = b) (p : a = a) : Nat :=
  have hiddenTransport := by
    have localStep := h ▸ p
    exact localStep
  sorry
/-- Establish a fact by cases inside a local proof. -/
def alternatives (a b : Nat) (h : a = b) (p : a = a) (s : Bool) : Nat :=
  have hiddenTransport := by
    cases s with
    | false => exact h ▸ p
    | true => exact (Eq.refl b)
  sorry
/-- A proof pipeline with two tactics. -/
def chainProof (p : True) : Nat :=
  have hiddenTransport := by
    have localStep := p |> id
    exact localStep
  sorry
/-- A missing number is still data when it follows a proof. -/
def pipeline (check : Nat → True → Nat) (cert : Nat → True) : Nat :=
  have result := sorry |> cert |> check sorry
  result + sorry
/-- A recursive group can produce values from proof inputs. -/
def adjacent (check : Nat → True → Nat) (cert : Nat → True) : Nat :=
  let rec inner (n : Nat) : Nat := cert sorry |> check sorry
  inner sorry
"""
TRANSPORT_SITES = [(6, 3), (13, 3), (19, 3), (22, 41), (23, 12), (26, 56), (27, 9)]

CASES = [("trailing", 606, 468), ("inline", 616, 528), ("grouping", 192, 168)]


class HelperScopes(unittest.TestCase):
    def check_examples(self, read):
        original = read(HELPERS)
        changed = read(HELPERS.replace("proofMarker", "otherMarker"), original)
        for report in (original, changed):
            self.assertEqual([(i, j) for _, i, j in coordinates(report)], POSITIONS)
            self.assertFalse(any(x["rule"] in {"COR005", "COR006"} for x in report["findings"]))
            for form in ("text", "html", "markdown", "json", "sarif"):
                output = render(report, form)
                self.assertNotIn("proofMarker", output)
                self.assertNotIn("otherMarker", output)
        self.assertEqual(original["score"], changed["score"])
        self.assertEqual(changed["comparison"]["retained"], len(original["findings"]))
        self.assertFalse(gate(original, fail_on="error")["passed"])
        self.assertTrue(gate(changed, fail_on="error")["passed"])
        cert = read(TRANSPORT)
        self.assertEqual([(i, j) for _, i, j in coordinates(cert)], TRANSPORT_SITES)
        self.assertFalse(any(x["rule"] == "COR006" for x in cert["findings"]))

    def test_source(self):
        self.check_examples(source)
        # A tactic can itself contain equality substitution or a pipeline.
        # Neither makes an untyped local proof into a program statement.
        doc = source(TRANSPORT)
        self.assertEqual(
            doc["files"][0]["embedded_ranges"][:3], [[3, 3, 5, 20], [9, 3, 12, 32], [16, 3, 18, 20]]
        )
        check_examples_grid(self, source, CASES)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_examples(evaluate)
        check_examples_grid(self, evaluate, CASES)

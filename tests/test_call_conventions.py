"""Program values next to proofs in terms, pattern fallbacks and overloaded declarations."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source
from tests.test_sequences import OVERLOADED

CASES = [("fallbacks", 987, 504), ("terms", 192, 128)]
EXPECTED = [
    ("recover", 32, 56),
    ("display", 35, 7),
    ("stockCount", 37, 63),
    ("code", 39, 68),
    ("byDefault", 42, 25),
]
CONVENTIONS = """namespace Inventory
/-- A label carries the stock code. -/
structure Label where
  id : Nat
/-- Stock indexed by its size. -/
structure Stock (n : Nat) where
  contents : Vector Nat n
/-- A proof that an amount fits. -/
def Accept (n : Nat) (limit : optParam Nat 5) : Prop := n ≤ limit
end Inventory

open Inventory
/-- Recognize an empty label. -/
def Label (n : Nat) : Prop := n = 0
/-- Compare two amounts. -/
def Stock (n k : Nat) : Prop := n = k
/-- Name a stored result. -/
structure Accept where
  code : Nat
/-- Supply an implicit zero. -/
def Default (n : optParam Nat 0) : Prop := n = 0
/-- Compare two defaults. -/
def Defaults (n : optParam Nat 0) (k : Nat := 0) : Prop := n = k
/-- Infer an input by tactic. -/
def ByTactic (n : Nat := by exact 0) : Prop := n = 0
/-- An ungrouped parameter after a grouped one. -/
def Grouped (n m : Nat) (k : Nat := 0) : Prop := n = m+k
/-- Supply a default argument to a function. -/
def FunctionDefault : optParam Nat 0 → Prop := fun n => n = 0

/-- Use the data type and the predicate together. -/
def recover (get : Label → Label 0 → Nat) : Nat := get sorry sorry
/-- Keep the data hole beside the supplied proof. -/
def display (get : Nat → Label 0 → Nat) (privateMarker : Label 0) : Nat :=
  get sorry privateMarker
/-- Apply the data type to one input and the predicate to two. -/
def stockCount (get : Stock 3 → Stock 3 3 → Nat) : Nat := get sorry sorry
/-- Use a predicate from an open namespace. -/
def code (get : Accept → Accept 0 → Accept 0 1 → Nat) : Nat := get sorry sorry sorry
/-- Test the two ways to request a default. -/
def byDefault (get : Default → Defaults → ByTactic → Nat → Nat) : Nat :=
  get sorry sorry sorry sorry
/-- Test a required group before an optional argument. -/
def byGroup (get : Grouped 1 1 → Grouped 2 1 1 → Nat) : Nat := get sorry sorry
/-- The optional argument may appear in a type. -/
def byFunction (get : FunctionDefault → Nat) : Nat := get sorry
/-- A proof with an optional argument. -/
def checkDefault : Default := sorry
/-- A second kind of proof. -/
def checkFunction : FunctionDefault := sorry
/-- A proof of the default predicate with two defaults. -/
def checkDefaults : Defaults := sorry
"""


class Conventions(unittest.TestCase):
    def check_arity(self, read):
        baseline = None
        for proof in ["privateMarker", "rfl", "(by exact sorry)"]:
            text = CONVENTIONS.replace("get sorry privateMarker", "get sorry " + proof)
            report = read(text, baseline)
            self.assertEqual(report["summary"]["units"], 18)
            self.assertEqual(report["summary"]["proofs_excluded"], 3)
            self.assertEqual(report["summary"]["embedded_excluded"], 11)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(coordinates(report), EXPECTED)
            self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
            for fmt in ("html", "json", "sarif", "text", "markdown"):
                self.assertNotIn("privateMarker", render(report, fmt))
            if baseline:
                self.assertTrue(gate(report, fail_on="error")["passed"])
                self.assertEqual(report["score"], baseline["score"])
                self.assertEqual(report["comparison"]["retained"], len(baseline["findings"]))
            baseline = report

    def check_required(self, read):
        # A default target cannot supply a missing measurement.
        for default in ["Nat := 0", "optParam Nat 0"]:
            text = OVERLOADED.replace(
                "Goal (n : Nat) : Prop := n = 0",
                f"Goal (n : Nat) (target : {default}) : Prop := n = target",
            )
            result = read(text + "def specified (use : Goal 1 1 → Nat) : Nat := use sorry\n")
            self.assertEqual(
                coordinates(result),
                [
                    ("reading", 7, 47),
                    ("input", 10, 21),
                    ("monitor", 16, 15),
                    ("openResult", 18, 51),
                    ("withFallback", 32, 36),
                ],
            )
            self.assertFalse(any(d["rule"] == "COR006" for d in result["findings"]))

    def test_source(self):
        self.check_arity(source)
        self.check_required(source)
        check_examples_grid(self, source, CASES)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_arity(evaluate)
        self.check_required(evaluate)
        check_examples_grid(self, evaluate, CASES)

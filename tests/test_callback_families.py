"""Get application boundaries right when names, grouping or layout change."""

import shutil
import unittest

from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source

CASES = [("families", 450, 1351), ("choices", 126, 126), ("resumed", 128, 96)]

DEFAULTS = """/-- Check the assigned count. -/
def Initial (n := 0) : Prop := n = 0
/-- Share a default between two inputs. -/
def Generated (n m : Nat := 0) : Prop := n = m
/-- Read counts validated with the assigned defaults. -/
def load (read : Initial → Generated → Nat → Nat) : Nat :=
  read sorry sorry sorry
/-- Invoke the default without an explicit input. -/
def zero : Initial := sorry
/-- Supply one of the defaults. -/
def alternate (read : Generated 0 → Nat) : Nat := read sorry
/-- Use both defaulted positions explicitly. -/
def changed (read : Generated 1 1 → Nat) : Nat := read sorry
"""

RESUMED = """/-- Check the reading before returning the count. -/
def resumed (check : True → IO Unit) (yes : Bool) : IO Nat := do
  let n :=
    let x := 1
    x+1; if yes then check <| trivial
                     return sorry
  return n
/-- Report a missing value, then use a fallback. -/
def recover (first : Option Nat) (check : True → IO Unit) (cert : Nat → True) : IO Nat := do
  let some x := first
    | check <| cert sorry
      return sorry
  return x
"""

ALIASES = """def EmptyCount : Prop := True
def Beside := fun EmptyCount : Type => EmptyCount
def access (read : Beside Nat → Nat) : Nat := read sorry
def exampleData : Beside Nat := sorry

def Key : Type := Nat
def Carry := fun Key : Prop => Key
def certificate (read : Carry True → Nat) : Nat := read sorry
def exampleProof : Carry True := sorry

namespace Archive
structure Entry where
  code : Nat
end Archive
open Archive
def Compare (n k : Nat) : Prop := n = k
abbrev Entry := Compare 1
def entry (read : Entry → Entry 1 → Nat) : Nat := read sorry sorry
"""


class CallbackFamilies(unittest.TestCase):
    def check_aliases(self, read):
        for text in [ALIASES, ALIASES.replace("EmptyCount : Type", "(EmptyCount : Type)")]:
            report = read(text)
            self.assertEqual(report["summary"]["units"], 11)
            self.assertEqual(report["summary"]["proofs_excluded"], 1)
            self.assertEqual(report["summary"]["embedded_excluded"], 2)
            self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
            self.assertEqual(
                coordinates(report),
                [("access", 3, 52), ("exampleData", 4, 33), ("entry", 18, 56)],
            )

    def check_defaults(self, read):
        result = read(DEFAULTS)
        self.assertEqual(coordinates(result), [("load", 7, 20)])
        self.assertEqual(result["summary"]["proofs_excluded"], 1)
        self.assertFalse(any(d["rule"] == "COR006" for d in result["findings"]))

    def check_continuations(self, read):
        for ident in ["first", "reading"]:
            text = RESUMED.replace("first", ident)
            baseline = read(text)
            self.assertFalse(any(d["rule"] == "COR006" for d in baseline["findings"]))
            self.assertEqual(coordinates(baseline), [("resumed", 6, 29), ("recover", 12, 14)])
            self.assertFalse(gate(baseline, fail_on="error")["passed"])
            fixed = read(text.replace("return sorry", "return 0"), baseline)
            self.assertEqual(coordinates(fixed), [])
            self.assertTrue(gate(fixed, fail_on="error")["passed"])
            self.assertEqual(fixed["comparison"]["resolved"], 2)

    def test_source(self):
        self.check_aliases(source)
        self.check_defaults(source)
        self.check_continuations(source)
        check_examples_grid(self, source, CASES)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_aliases(evaluate)
        self.check_defaults(evaluate)
        self.check_continuations(evaluate)
        check_examples_grid(self, evaluate, CASES)

"""Keep implicit type arguments from project-defined functions across imports."""

import shutil
import unittest
from itertools import permutations

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

HELPERS = """set_option linter.unusedVariables false
def keep {α : Sort u} (v : α) : α := v
def same {α : Sort u} (x y : α) : Prop := x = y
def compareValues (x y : α) : Prop := x = y
def agrees {α : Type} (n : Nat) (a : α) : Prop := a = a ∧ n = n
def wrap {α : Type} (x : α) : Option α := some x
def held {α : Type} (x : Option α) : Prop := x = x
"""
CHARGES = """def baseValue := 7
def initial (n : Nat) (k : Nat := n) (ok : keep k = 7) (paid : True) := 7
def publicPrice (n : True) (k : True := n) (ok : same k True.intro) (amt : Nat) := 11
def extra (n : Nat) (k : Nat := n) (ok : same k 7) (paid : True) := 7
def locked (n : Nat) (k : Nat := n) (ok : @same Nat k k) (paid : True) := 7
def byName (n : Nat) (k : Nat := n) (ok : same (α := Nat) k k) (paid : True) := 7
def inferred (n : Nat) (k : Nat := n) (ok : compareValues k 7) (paid : True) := 7
def firstSlot (n : Nat) (k : Nat := n) (ok : agrees k 7) (paid : True) := 7
def otherSlot (n : Nat) (k : Nat := n) (ok : agrees 7 k) (paid : True) := 7
def implicitType (n : Nat) (k : Nat := n) (ok : @keep _ k = 7) (paid : True) := 7
def nestedValue (n : Nat) (k : Nat := n) (ok : held (some k)) (paid : True) := 7
def byResult (n : Nat) (k : Nat := n) (ok : wrap k = some 7) (paid : True) := 7
def checked (n : Nat) (k : Nat := n) (ok : Nat.succ (keep k) = Nat.succ k) (paid : True) := 7
"""
CLIENT = """def first : Nat :=
  let run := initial (ok := (rfl : keep 7 = 7))
  run (by let _memo := baseValue; exact sorry)
def second : Nat :=
  let run := publicPrice (ok := (by rfl : same True.intro True.intro))
  run (by exact sorry)
def third : Nat :=
  let run := extra (ok := (by rfl : same 7 7))
  run (by let _memo := baseValue; exact sorry)
def fourth : Nat :=
  let run := locked (ok := by rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def fifth : Nat :=
  let run := byName (ok := by rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def sixth : Nat :=
  let run := inferred (ok := (by rfl : compareValues 7 7))
  run (by let _memo := baseValue; exact sorry)
def seventh : Nat :=
  let run := firstSlot (ok := by exact ⟨rfl, rfl⟩)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def eighth : Nat :=
  let run := otherSlot (ok := (by exact ⟨rfl, rfl⟩ : agrees 7 7))
  run (by let _memo := baseValue; exact sorry)
def ninth : Nat :=
  let run := implicitType (ok := (by rfl : keep 7 = 7))
  run (by let _memo := baseValue; exact sorry)
def tenth : Nat :=
  let run := nestedValue (ok := (by rfl : held (some 7)))
  run (by let _memo := baseValue; exact sorry)
def eleventh : Nat :=
  let run := byResult (ok := (by rfl : wrap 7 = some 7))
  run (by let _memo := baseValue; exact sorry)
def twelfth : Nat :=
  let run := checked (ok := rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
#guard first == 7
#guard second == 11
#guard third == 7
#guard fourth == 7
#guard fifth == 7
#guard sixth == 7
#guard seventh == 7
#guard eighth == 7
#guard ninth == 7
#guard tenth == 7
#guard eleventh == 7
#guard twelfth == 7
"""
EXPECTED = [7, 13, 16, 22, 37]


class ProjectTypeArguments(unittest.TestCase):
    def inspect(self, result, rows):
        self.assertEqual(locations(result), [(i, 17) for i in rows])
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertEqual(result["summary"]["checks"], 12)
        self.assertEqual(gate(result, fail_on="error")["passed"], not rows)
        for kind in ("html", "json", "text", "markdown", "sarif"):
            self.assertNotIn("_memo", render(result, kind))

    def combined(self, reader):
        text = HELPERS + CHARGES + CLIENT
        report = reader(text)
        self.inspect(report, [i + 19 for i in EXPECTED])
        for targets in references(report).values():
            self.assertNotIn("baseValue", targets)
        self.inspect(reader(text.replace("(by exact sorry)", "7")), [])

    def test_source(self):
        self.combined(lambda text: assess({"Rates.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.combined(evaluate)

    def test_all_file_orders(self):
        files = [
            ("Helpers.lean", HELPERS),
            ("Charges.lean", "import Helpers\n" + CHARGES),
            ("Client.lean", "import Charges\n" + CLIENT),
        ]
        for order in permutations(files):
            with self.subTest(order=[k for k, _ in order]):
                result = assess(dict(order))
                self.inspect(result, EXPECTED)
                self.assertEqual(
                    {d["path"] for d in result["findings"] if d["severity"] == "error"},
                    {"Client.lean"},
                )

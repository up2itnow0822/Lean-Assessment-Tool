"""Regression pairs for typed calls at expression and statement boundaries."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_recursive_blocks import source
from tools.callback_study import generate

CALLS = """/-- Select a value after a certified decision. -/
def choose (check : Nat → True → Bool) (proofLabelA : True) : Nat :=
  if check sorry proofLabelA then 1 else 2
/-- Inspect the returned value. -/
def current (call : Nat → True → Nat) (proofLabelB : True) : Nat :=
  match call sorry proofLabelB with
  | 0 => 1
  | x => x
/-- Provide the result type. -/
def asNumber (call : Nat → True → Nat) (proofLabelC : True) : Nat :=
  show Nat from call sorry proofLabelC
/-- Split the arguments between lines. -/
def split (call : (Nat → (True → Nat))) (proofLabelD : True) : Nat :=
  let n := call
    sorry
    proofLabelD
  n
"""
SITES = [("choose", 3, 12), ("current", 6, 14), ("asNumber", 11, 22), ("split", 15, 5)]


SHADOW = """/-- Pass a result onward. -/
def useStep (f : True → Nat) (n : Nat) := f trivial + n
/-- Do not absorb the second argument of an outer function. -/
def groupedUse (f : True → Nat) : Nat := useStep ((f)) sorry
/-- A partial application leaves the final argument to the caller. -/
def groupedPartial (f : Nat → True → Nat) : Nat := useStep (f sorry) sorry
/-- A partial application still binds the next argument when in first position. -/
def partialApply (f : Nat → True → Nat) : Nat := (f sorry) sorry
/-- The return from an effect. -/
def fromEffect (f : True → Id Nat) : Nat := Id.run do
  let f ← f sorry
  return (f + 1)
/-- The input used in the initializer is the outer function. -/
def valueIn (f : True → Nat) : Nat := Id.run do
  let mut f := f sorry
  f := f + 1
  return f
/-- The body uses the inner binder only. -/
def newInner (f : True → Nat) : Nat :=
  let func (f : Nat → Nat) : Nat := f sorry
  func Nat.succ + f sorry
/-- A shadowing lambda and another application. -/
def newLambda (f : True → Nat) : Nat :=
  let func := fun (f : Nat → Nat) => f sorry
  func Nat.succ + f sorry
/-- Keep an inner data call after the outer proof. -/
def innerStep (f : True → Nat) : Nat :=
  let f (n : Nat) := f sorry + n
  f sorry
/-- A nested function in the new initializer. -/
def mutually (f : True → Nat) : Nat :=
  let f := fun n => f sorry + n
  f sorry
/-- Select either a callback from the option or use the parameter. -/
def fallback (f : True → Nat) (item : Option (Nat → Nat)) : Nat := Id.run do
  let some f := item | return f sorry
  return f sorry
/-- A separate binder after a condition. -/
def fallthrough (f : True → Nat) (item : Option (Nat → Nat)) : Nat :=
  if let some f := item then f sorry else f sorry
/-- Use both arms of an option. -/
def pattern (f : True → Nat) (item : Option (Nat → Nat)) : Nat :=
  match item with
  | some f => f sorry
  | none => f sorry
/-- Switch the role in the loop. -/
def loopChange (f : True → Nat) (ops : List (Nat → Nat)) : Nat := Id.run do
  let mut t := 0
  for f in ops do
    t := t + f sorry
  return f sorry + t
/-- The block ends before the other arm. -/
def ifScope (f : True → Nat) (yes : Bool) : Nat :=
  if yes then
    let f := Nat.succ
    f sorry
  else f sorry
/-- Read in a list comprehension. -/
def mapReading (f : True → Nat) (steps : List (Nat → Nat)) : Nat :=
  (steps.map (fun f => f sorry)).length + f sorry
/-- Consecutive statements can discard a value. -/
def beforeEnd (f : True → Id Unit) : Nat := Id.run do
  f sorry
  f sorry
  return sorry
/-- An assignment with no space. -/
def groupedArgs (f : True → Nat → Nat) : Nat :=
  f (by exact sorry) (by exact sorry)
/-- An active name unmasked after the new local. -/
def scopedValue (f : True → Nat) : Nat :=
  let v := (let f := Nat.succ; f sorry)
  f sorry + v
/-- An outer argument beginning with a callback name. -/
def layered (f : True → Nat) : Nat :=
  let v := f
  useStep v sorry
/-- Final application via low precedence. -/
def low (f : True → Nat) : Nat := f <| sorry
/-- Final application with the first argument explicit. -/
def lowSecond (f : Nat → True → Nat) : Nat := f sorry <| sorry
/-- Explicit application. -/
def directExplicit (f : True → Nat) : Nat := @f sorry
/-- A data callback used as an element of another definition. -/
def listInit (f : True → Nat) : Nat :=
  [f sorry, f sorry].length
/-- Preserve a projection as one argument. -/
def useProjection (f : Nat → True → Nat) (t : Nat × Nat) : Nat :=
  f t.1 sorry
/-- Leave the result of the binding partially applied. -/
def notArgument (f : Nat → True → Nat) : Nat :=
  let k := f sorry
  sorry
/-- Parentheses around the entire expression. -/
def down (f : True → Nat) : Nat :=
  (f
    sorry)
"""

# Expected locations of data placeholders, counting code points from one.
POSITIONS = [
    (4, 56),
    (6, 63),
    (6, 70),
    (8, 53),
    (20, 39),
    (24, 40),
    (29, 5),
    (33, 5),
    (37, 12),
    (40, 32),
    (44, 17),
    (50, 16),
    (56, 7),
    (60, 26),
    (65, 10),
    (68, 32),
    (71, 34),
    (76, 13),
    (80, 49),
    (91, 14),
    (92, 3),
]


def coordinates(report):
    return [
        (x["declaration"], x["line"], x["column"])
        for x in report["findings"]
        if x["rule"] == "COR001"
    ]


class CallbackSites(unittest.TestCase):
    def check_examples(self, read):
        controls = read(SHADOW)
        self.assertEqual([(row, col) for _, row, col in coordinates(controls)], POSITIONS)
        self.assertFalse(any(d["rule"] == "COR006" for d in controls["findings"]))
        original = read(CALLS)
        comparison = read(CALLS.replace("proofLabel", "otherLabel"), original)
        for result in (original, comparison):
            self.assertEqual(coordinates(result), SITES)
            for form in ("text", "markdown", "html", "sarif", "json"):
                rendered = render(result, form)
                self.assertNotIn("proofLabel", rendered)
                self.assertNotIn("otherLabel", rendered)
        self.assertEqual(comparison["score"], original["score"])
        self.assertEqual(comparison["comparison"]["retained"], len(original["findings"]))
        self.assertTrue(gate(comparison, fail_on="error")["passed"])

    def check_study(self, read):
        text, expected = generate("both")
        result = read(text)
        self.assertEqual(len(expected), 782)
        self.assertEqual(result["summary"]["units"], 630)
        self.assertEqual(coordinates(result), expected)
        self.assertFalse(any(d["rule"] == "COR006" for d in result["findings"]))
        return result

    def test_source(self):
        self.check_examples(source)
        baseline = self.check_study(source)
        proof_only, expected = generate("proof-tactic")
        edited = source(proof_only, baseline)
        self.assertEqual(coordinates(edited), expected)
        self.assertEqual(edited["comparison"]["retained"], len(baseline["findings"]))
        self.assertEqual(edited["score"], baseline["score"])
        complete, _ = generate("proof-gaps")
        self.assertTrue(gate(source(complete), fail_on="error")["passed"])

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_examples(evaluate)
        self.check_study(evaluate)

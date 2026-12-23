"""A semicolon can belong to a proof, a callback or the enclosing program."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_recursive_groups import holes, tokens

KEEP = """/-- Keep a certified amount. -/
def keep (n : Nat) (_p : True) : Nat := n
"""
PROOFS = (
    KEEP
    + """/-- Select the first working proof. -/
def chooseAmount (n : Nat) : Nat :=
  let rec privateWitness : True := by
    first
    | skip; exact sorry
    | trivial
  keep n privateWitness
/-- Try the next alternative. -/
def alternative (n : Nat) : Nat :=
  let rec privateWitness : True := by first | fail | skip; exact sorry
  keep n privateWitness
/-- Local proof through a lambda. -/
def provide (n : Nat) : Nat :=
  let privateWitness : Nat → True := fun _ => by skip; exact sorry
  keep n (privateWitness n)
/-- Nested alternatives in an equation. -/
def useIndex (n : Nat) : Nat :=
  let rec privateWitness : Nat → True
    | 0 => by solve | skip; exact sorry | trivial
    | i+1 => privateWitness i
  keep n (privateWitness n)
"""
)

PROGRAM = (
    KEEP
    + """/-- Incomplete return after a mutation. -/
def update (n : Nat) : Nat := Id.run do
  let mut total := n
  let rec privateWitness : True := trivial
  total := total + 1; return keep (total + sorry) privateWitness
/-- A fallback is a branch within this block. -/
def defaultValue (value : Option Nat) : Nat := Id.run do
  let rec privateWitness : True := trivial
  let some n := value | return keep sorry privateWitness
  return keep n privateWitness
/-- An executable goal. -/
def fromGoal : Nat := by
  let rec privateWitness : True := trivial
  skip; exact keep sorry privateWitness
/-- Local proof inside a nested group. -/
def pairValue (n : Nat) : Nat :=
  let rec privateWitness : True := trivial
  let rec base : Nat := n + 1,
          estimate : Nat := keep (base + sorry) privateWitness
  estimate
/-- The comma ends a member but the outer name is still in scope. -/
def sumValue (n : Nat) : Nat :=
  let rec privateWitness : True := trivial
  let rec base : Nat := n + 1, estimate : Nat := base + 1
  keep (estimate + sorry) privateWitness
"""
)

SHADOW = (
    KEEP
    + """/-- Read the value in a nested effect. -/
def calibration (op : Nat → Nat) : IO Nat := do
  let rec step : True := trivial
  let compute : (Nat → Nat) → IO Nat := fun (step : Nat → Nat) => do
    IO.println "reading"; return (step sorry)
  let result ← compute op
  return keep result step
/-- Call a different step in a nested block. -/
def derived (op : Nat → Nat) : Nat :=
  let rec step : True := trivial
  let compute := fun (step : Nat → Nat) => Id.run do
    pure (); return (step sorry)
  keep (compute op) step
"""
)


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


class LocalBlocks(unittest.TestCase):
    def compare(self, read):
        expected = [
            (7, "update"),
            (11, "defaultValue"),
            (16, "fromGoal"),
            (21, "pairValue"),
            (27, "sumValue"),
        ]
        initial = read(PROGRAM)
        renamed = read(PROGRAM.replace("privateWitness", "secretCertificate"), initial)
        for doc in (initial, renamed):
            self.assertEqual(holes(doc), expected)
            self.assertEqual(doc["summary"]["units"], 6)
            self.assertFalse(any(d["rule"] == "COR006" for d in doc["findings"]))
            for form in ("json", "text", "markdown", "html", "sarif"):
                rendered = render(doc, form)
                self.assertNotIn("privateWitness", rendered)
                self.assertNotIn("secretCertificate", rendered)
        self.assertEqual(renamed["score"], initial["score"])
        self.assertEqual(renamed["comparison"]["retained"], len(initial["findings"]))
        self.assertFalse(gate(initial, fail_on="error")["passed"])
        self.assertTrue(gate(renamed, fail_on="error")["passed"])
        self.assertEqual(holes(read(SHADOW)), [(7, "calibration"), (14, "derived")])
        proofs = read(PROOFS)
        self.assertFalse(holes(proofs))
        self.assertTrue(gate(proofs, fail_on="error")["passed"])

    def test_source(self):
        self.compare(source)
        self.assertNotIn("privateWitness", str(tokens(PROOFS + PROGRAM[len(KEEP) :])))
        self.assertNotIn("sorry", str(tokens(PROOFS)))

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.compare(evaluate)

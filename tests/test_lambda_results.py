"""A lambda's input can carry evidence while its returned expression computes data."""

import re
import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

CALLS = """/-- Use a callback carrying a verified input. -/
def amount : (True → Nat → Nat) → Nat :=
  fun verify ↦ verify sorry 3

/-- Direct lambda with a visible input type. -/
def posted : (True → Nat → Nat) → Nat :=
  fun (verify : True → Nat → Nat) ↦ verify sorry 3

/-- Keep the second missing value. -/
def diff : (True → Nat → Nat) → Nat :=
  fun verify ↦ verify sorry sorry

/-- A second lambda returning an unfinished amount. -/
def charge : Nat → Nat → Nat :=
  fun _ ↦ fun _ ↦ by sorry

/-- The same grouping with two parameters together. -/
def charge2 : Nat → Nat → Nat :=
  fun _ _ ↦ by sorry

/-- The second supplied function still accepts an input proof. -/
def nested : Nat → (True → Nat → Nat) → Nat :=
  fun n ↦ fun verify ↦ verify sorry n

/-- In a single group. -/
def same : Nat → (True → Nat → Nat) → Nat :=
  fun n verify ↦ verify sorry n

/-- Explicit data after a proof. -/
def postedData : (True → Nat → Nat) → Nat :=
  fun (verify : True → Nat → Nat) ↦ verify sorry sorry

/-- Explicit proof after data. -/
def get : (Nat → True → Nat) → Nat :=
  fun k ↦ k sorry sorry

/-- A typed local function. -/
def localCall (n : Nat) : Nat :=
  let apply : (True → Nat → Nat) → Nat := fun verify ↦ verify sorry n
  apply (fun _ x ↦ x + 17)

#guard amount (fun _ n ↦ n + 41) == 44
#guard posted (fun _ n ↦ n + 41) == 44
#guard nested 12 (fun _ n ↦ n + 3) == 15
#guard same 18 (fun _ n ↦ n + 23) == 41
#guard localCall 7 == 24
"""
CALL_SITES = [(11, 29), (15, 22), (19, 16), (31, 50), (35, 13)]

VALUES = """/-- Read the proven input. -/
def verified (_ok : True) (n : Nat) : Nat := n
/-- Read an ordinary input. -/
def higher (f : (Nat → Nat) → Nat) (_g : True → Nat → Nat) := f Nat.succ
/-- Apply the reader to a proof and an amount. -/
def immediate : Nat :=
  (fun f ↦ f sorry 3) verified
/-- Do not pass the second argument of higher into its first. -/
def distinct : Nat :=
  higher (fun f ↦ f sorry) verified
/-- The inner reader needs a value. -/
def conceal (verified : Nat → Nat) : Nat :=
  (fun f ↦ f sorry) verified
/-- An inferred local shadows the global reader. -/
def localShadow : Nat :=
  let verified := Nat.succ
  (fun f ↦ f sorry) verified
/-- An inner parameter overrides the earlier callback. -/
def nestedShadow : (True → Nat) → Nat :=
  fun f ↦ (fun (f : Nat → Nat) ↦ f sorry) Nat.succ + f sorry
/-- Both assignments need an amount. -/
def chooseRate (b : Bool) : Nat → Nat :=
  if b then fun _ ↦ by sorry else fun _ ↦ by sorry
/-- Different branches of a returned function. -/
def convert : Bool → Nat :=
  fun b ↦ if b then by sorry else by sorry
/-- A pair of partially written functions. -/
def make : (Nat → Nat) × (Nat → Nat) :=
  (fun n ↦ by sorry, fun m ↦ by sorry)
/-- Two amounts due. -/
def split : Nat → Nat × Nat :=
  fun _ ↦ (by sorry, by sorry)
/-- A local proof cannot substitute for the following computation. -/
def after : Nat → Nat :=
  fun _ ↦
    let ok : True := by sorry
    by sorry
/-- The condition takes a proof, as does the selected function. -/
def complete : Bool → Nat :=
  fun b ↦ if verified (by sorry) 3 == 3 then verified (by sorry) 4 else verified sorry 5
/-- Do not reclassify the proof argument of the returned operation. -/
def explicit (b : Bool) : Nat :=
  if b then verified (by sorry) 6 else verified sorry 7
/-- A proof argument belongs to the enclosing call. -/
def viaHigher : Nat :=
  (fun f ↦ f sorry sorry) verified
#guard immediate == 3
#guard complete false == 4
#guard explicit true == 6
#guard explicit false == 7
"""
VALUE_SITES = [
    (10, 21),
    (13, 14),
    (17, 14),
    (20, 36),
    (23, 24),
    (23, 46),
    (26, 24),
    (26, 38),
    (29, 15),
    (29, 33),
    (32, 15),
    (32, 25),
    (37, 8),
    (46, 20),
]


def revise(text, sites, finish):
    """The expected sites are handwritten coordinates in the original program."""
    lines = []
    for i, line in enumerate(text.splitlines(keepends=True), 1):

        def replace(hit, number=i):
            tactic = hit.string[: hit.start()].endswith("by ")
            if (number, hit.start() + 1) in sites:
                if not finish:
                    return "sorry"
                return "exact 9" if tactic else "9"
            return "exact True.intro" if tactic else "(by exact True.intro)"

        lines.append(re.sub(r"\bsorry\b", replace, line))
    return "".join(lines)


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


def errors(r):
    return [(f["rule"], f["line"], f["column"]) for f in r["findings"] if f["severity"] == "error"]


class LambdaResultTests(unittest.TestCase):
    def check_values(self, read):
        text = CALLS + VALUES
        sites = CALL_SITES + [(line + CALLS.count("\n"), column) for line, column in VALUE_SITES]
        original = read(text)
        self.assertEqual(original["summary"]["checks"], 9)
        self.assertEqual(errors(original), [("COR001", line, column) for line, column in sites])
        proof = read(revise(text, sites, False), baseline=original)
        self.assertEqual(proof["score"], original["score"])
        self.assertEqual(proof["comparison"]["new"], 0)
        self.assertEqual(proof["comparison"]["resolved"], 0)
        self.assertEqual(len(errors(proof)), len(sites))
        self.assertNotIn("True.intro", str(proof["findings"]))
        repaired = read(revise(text, sites, True), baseline=proof)
        self.assertEqual(errors(repaired), [])
        cleared = [f for f in repaired["comparison"]["resolved_findings"] if f["rule"] == "COR001"]
        self.assertEqual(len(cleared), len(sites))

    def test_source(self):
        self.check_values(source)

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_lean(self):
        self.check_values(evaluate)

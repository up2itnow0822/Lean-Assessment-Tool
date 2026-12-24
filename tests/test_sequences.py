"""Distinguish terms within actions and later calls to a local helper."""

import shutil
import unittest

from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source

CASES = [("expression", 495, 325), ("continuation", 564, 630), ("actions", 1200, 960)]
SAMPLE = """/-- Evaluate a local callback without starting an action sequence. -/
def localGet (step : Nat → True → Nat) : Nat := Id.run do
  let get := fun (n : Nat) => step n
    sorry
  return get 1
/-- The condition is part of the initializer. -/
def chooseResult (step : True → Nat) (yes : Bool) : Nat := Id.run do
  let n := if yes then step
    sorry else 0
  return n
/-- Read the local helper after a nonrecursive binding. -/
def adjust (x : Nat) (read : Nat → True → Nat) : Nat :=
  let n := x + 1
  read n sorry
where
  read (value : Nat) (_ok : True) : Nat := value
/-- Use the same layout for a program argument. -/
def unfinished (step : Nat → Nat → Nat) : Nat := Id.run do
  let get := fun (n : Nat) => step n
    sorry
  return get 1
/-- Use the local program signature after an earlier let statement. -/
def adjustReading (x : Nat) (read : Nat → True → Nat) : Nat :=
  let n := x + 1
  read n sorry
where
  read (v delta : Nat) : Nat := v + delta
"""


# The standard library exports Lean.Meta.Grind.Goal as a structure.
# The predicate in this file requires a number before it can be a type.
OVERLOADED = """import Lean
open Lean Meta Grind

/-- A predicate of a number, sharing a name with a type from Grind. -/
def Goal (n : Nat) : Prop := n = 0

def reading (step : Goal → Nat) : Nat := step sorry
def evidence (step : Goal 0 → Nat) : Nat := step sorry

def input : Goal := sorry
def output : Goal 0 := sorry

def monitor (x : Nat) : Nat := Id.run do
  let rec step (_item : Goal) : Nat := x
  let some y := some x | return x
  return step sorry

def openResult (step : Nat → Goal) : Goal := step sorry
def openProof (step : Nat → Goal 0) : Goal 0 := step sorry

abbrev Accept := _root_.Goal
def byAlias : Accept 0 := sorry

def Optional (n : Nat := 0) : Prop := n = 0
def byDefault : Optional := sorry

def status : Nat → Bool := fun n => n == 0
def byBool (step : status 0 → Nat) : Nat := step sorry

def withFallback (inbox : Option Nat) (check : Goal 0 → IO Unit) : IO Nat := do
  let some n ← pure inbox | check sorry
                            return sorry
  return n
"""


PREDICATES = """def Equal (a b : Nat) : Prop := a = b
def Valid (n : Nat) : Prop := n = 0
def pairProof : Equal 1 1 := sorry
def relationProof : Trans Equal Equal Equal := sorry
def letProof : let same := Equal; same 3 3 := sorry
def viaLet : let ok := Valid; ok 0 := sorry
abbrev Grouped := (Valid)
def viaName : Grouped 1 := sorry
def asFunction (f : Equal 0 0 → Nat) : Nat := f sorry
def asValue (f : Nat → Nat) : Nat := f sorry

structure Counter where
  cost : Nat
def Counter.Ready (m : Counter) : Prop := m.cost = 0
def localProof (m : Counter) : let ready := m.Ready; ready := sorry
def directProof (m : Counter) : m.Ready := sorry
def fieldProof (m : Counter) (read : m.Ready → Nat) : Nat := read sorry
def fieldData (m : Counter) (read : Nat → m.Ready → Nat) : Nat := read sorry sorry
"""


class SequenceApplications(unittest.TestCase):
    def check_bindings(self, read):
        report = read(SAMPLE)
        self.assertEqual(coordinates(report), [("unfinished", 20, 5), ("adjustReading", 25, 10)])
        self.assertFalse(gate(report, fail_on="error")["passed"])
        # Repair only the two program holes. The others are proofs.
        lines = SAMPLE.splitlines()
        for line in (20, 25):
            lines[line - 1] = lines[line - 1].replace("sorry", "2")
        solved = read("\n".join(lines) + "\n", report)
        self.assertEqual(coordinates(solved), [])
        self.assertEqual(solved["comparison"]["resolved"], 2)
        self.assertTrue(gate(solved, fail_on="error")["passed"])

    def check_names(self, read):
        report = read(OVERLOADED)
        self.assertEqual(report["summary"]["units"], 11)
        self.assertEqual(report["summary"]["proofs_excluded"], 4)
        self.assertEqual(report["summary"]["embedded_excluded"], 3)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertFalse(any(item["rule"] == "COR006" for item in report["findings"]))
        self.assertEqual(
            coordinates(report),
            [
                ("reading", 7, 47),
                ("input", 10, 21),
                ("monitor", 16, 15),
                ("openResult", 18, 51),
                ("withFallback", 32, 36),
            ],
        )

    def check_relations(self, read):
        report = read(PREDICATES)
        self.assertEqual(report["summary"]["units"], 9)
        self.assertEqual(report["summary"]["proofs_excluded"], 7)
        self.assertEqual(report["summary"]["embedded_excluded"], 3)
        self.assertFalse(any(item["rule"] == "COR006" for item in report["findings"]))
        self.assertEqual(coordinates(report), [("asValue", 10, 40), ("fieldData", 18, 72)])

    def test_source(self):
        self.check_names(source)
        self.check_relations(source)
        self.check_bindings(source)
        check_examples_grid(self, source, CASES)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_names(evaluate)
        self.check_relations(evaluate)
        self.check_bindings(evaluate)
        check_examples_grid(self, evaluate, CASES)

"""Ordinary callbacks in local helpers, equations and piped expressions."""

import shutil
import unittest

from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callbacks import positions
from tests.test_recursive_blocks import source

LOCALS = """/-- Read from a local function with two equations. -/
def localRead (op : Nat → True → Nat) (proofMarkerA : True) : Nat :=
  let read (callback : Nat → True → Nat) : Nat → Nat
    | 0 => callback sorry proofMarkerA
    | n+1 => n
  read op 0
/-- Read from a recursive local function. -/
def localLoop (op : Nat → True → Nat) (proofMarkerB : True) : Nat :=
  let rec visit (callback : Nat → True → Nat) : Nat → Nat
    | 0 => callback sorry proofMarkerB
    | n+1 => visit callback n
  visit op 2
/-- Read from a local function using match. -/
def localMatch (op : Nat → True → Nat) (proofMarkerC : True) : Nat :=
  let read (callback : Nat → True → Nat) (n : Nat) : Nat :=
    match n with
    | 0 => callback sorry proofMarkerC
    | i+1 => i
  read op 0
/-- Read from a top-level function with two equations. -/
def topRead (callback : Nat → True → Nat) (proofMarkerD : True) : Nat → Nat
  | 0 => callback sorry proofMarkerD
  | n+1 => n

/-- A reader in the second member of a local group. -/
def secondRead (source : Nat → True → Nat) (proofMarkerA : True) : Nat :=
  let rec base : Nat := 2,
          read (op : Nat → True → Nat) : Nat := op sorry proofMarkerA
  base + read source
/-- A reader at the head of the same group. -/
def firstRead (source : Nat → True → Nat) (proofMarkerB : True) : Nat :=
  let rec read (op : Nat → True → Nat) : Nat := op sorry proofMarkerB,
          base : Nat := 2
  base + read source

/-- Use a later helper with a pattern and a suffix. -/
def nextIn (data : Nat → True → Nat) (proofMarkerE : True) : Nat :=
  let rec base : Nat := 2,
          read (op : Nat → True → Nat) : Nat → Nat
    | 0 => op sorry proofMarkerE
    | n+1 => n
  read data base
/-- Match on a shadowing argument. -/
def nested (outer : True → Nat) (proofMarkerF : True) : Nat :=
  let choose (op : True → Nat) : Option (Nat → Nat) → Nat
    | some op => op sorry
    | none => op proofMarkerF
  choose outer none
/-- A callback inside a second local definition. -/
def board (source : Nat → True → Nat) (proofMarkerG : True) : Nat :=
  readRow source + base
where
  base : Nat := 1
  readRow (op : Nat → True → Nat) : Nat := op sorry proofMarkerG
/-- A data operation sharing the outer callback's name. -/
def privateRow (op : True → Nat) (proofMarkerH : True) : Nat :=
  row Nat.succ + op proofMarkerH
where
  row (op : Nat → Nat) : Nat := op sorry
/-- The final program hole follows a completed proof. -/
def through (check : True → Nat) (claim : Nat → True) : Nat :=
  let original := check <| claim sorry
  original + sorry
/-- Keep the unselected branch visible. -/
def pickSide (check : True → Bool) (claim : Nat → True) : Nat :=
  if check <| claim sorry then sorry else 2
/-- Group the complete input to a reverse pipe. -/
def reversed (check : True → Nat) (claim : Nat → True) : Nat :=
  (sorry |> claim |> check) + sorry
/-- Retain a real data argument of the next local call. -/
def earlier (n : Nat) (proofMarkerI : True) : Nat :=
  let read (a : Nat) (_p : True) := a + n
  read sorry proofMarkerI
/-- A plain array access followed by a proof. -/
def lastSlot (op : Nat → True → Nat) (xs : Array Nat) (bound : 0 < xs.size)
    (proofMarkerJ : True) : Nat :=
  op (xs[0]'bound) proofMarkerJ + sorry
"""
LOCALS_SITES = [
    (4, 21),
    (10, 21),
    (17, 21),
    (22, 19),
    (28, 52),
    (32, 52),
    (40, 15),
    (46, 21),
    (54, 47),
    (59, 36),
    (63, 14),
    (66, 32),
    (69, 31),
    (73, 8),
    (77, 35),
]

OPERANDS = """/-- Use linear application on a proof. -/
def proofOnly (check : True → Bool) (cert : Nat → True) : Bool :=
  check <| cert sorry
/-- Use a grouped data expression in a proof. -/
def groupedArg (check : True → Bool) (cert : Nat → True) : Bool :=
  check <| cert (sorry)
/-- Use a direct proof term. -/
def direct (check : True → Bool) : Bool :=
  check <| sorry
/-- Both the inner and outer applications compute data. -/
def dataOnly (check : Nat → Bool) (load : Nat → Nat) : Bool :=
  check <| load sorry
/-- A value, followed by a proof of validity. -/
def guarded (check : Nat → True → Bool) (cert : Nat → True) : Bool :=
  check sorry <| cert sorry
/-- Use a completed value in the same proof argument. -/
def repaired (check : True → Bool) (cert : Nat → True) : Bool :=
  check <| cert 1
"""
OPERANDS_SITES = [(12, 17), (15, 9)]

ALIGNMENT = """/-- Aligned call with two words. -/
def aligned (op : True → Nat) : Nat :=
  op
  sorry
/-- Aligned every argument. -/
def multiple (op : Nat → True → Nat) : Nat :=
  op
  sorry
  sorry
/-- Local assignment. -/
def lined (op : True → Nat) : Nat :=
  let n :=
    op
    sorry
  n
/-- Distinguish the next real expression. -/
def forward (op : True → Nat) : Nat :=
  let _ := op
  sorry
/-- Reverse a proof. -/
def rightCall (op : True → Nat) : Nat := sorry |> op
/-- Value and reverse-pipe proof. -/
def lastArgument (op : Nat → True → Nat) : Nat := sorry |> op sorry
/-- Reverse a proof expression. -/
def proofRight (op : True → Nat) (cert : Nat → True) : Nat := cert sorry |> op
/-- A genuine value supplied from the left. -/
def valueRight (op : True → Nat → Nat) : Nat := sorry |> op sorry
/-- Both data and checked value. -/
def mixed (op : True → Nat) : Nat := (sorry |> op) + sorry
/-- Chain a computation and a proof. -/
def chain (op : True → Nat) (cert : Nat → True) : Nat := sorry |> cert |> op
/-- Reverse proof at a branch boundary. -/
def branch (op : True → Nat) (ok : Bool) : Nat := if ok then sorry |> op else sorry
/-- The next expression occurs after the assignment. -/
def lexical (op : True → Nat) : Nat := let n := sorry |> op; n + sorry
/-- Anonymous evidence. -/
def anonymous (op : True → Nat) : Nat := op <| by exact sorry
/-- Nested body as a data argument. -/
def nestedData (op : True → Nat) (g : Nat → Nat) : Nat := g <| op <| by exact sorry
/-- Named local helper. -/
def localName (n : Nat) : Nat :=
  let step : True → Nat := fun _ => n
  step sorry
/-- Name a multi-argument local helper. -/
def typedName (n : Nat) : Nat :=
  let step (t : Nat) (_u : True) : Nat := n + t
  step sorry sorry
"""
ALIGNMENT_SITES = [(8, 3), (19, 3), (23, 63), (27, 49), (29, 54), (33, 79), (35, 66), (47, 8)]


class TermArguments(unittest.TestCase):
    def check_role(self, report, expected):
        self.assertEqual(positions(report), expected)
        self.assertFalse(any(t["rule"] == "COR006" for t in report["findings"]))
        for t in report["findings"]:
            if t["rule"] == "COR001":
                self.assertNotIn("proofMarker", t["excerpt"])
                self.assertNotIn("knownFact", t["excerpt"])

    def check_examples(self, read):
        original = read(LOCALS)
        self.check_role(original, LOCALS_SITES)
        self.assertEqual(original["summary"]["units"], 15)
        after = read(LOCALS.replace("proofMarker", "knownFact"), original)
        # The shorter proof name moves the final program argument left by two columns.
        self.check_role(after, [*LOCALS_SITES[:-1], (77, 33)])
        self.assertEqual(original["score"], after["score"])
        self.assertEqual(after["comparison"]["retained"], len(original["findings"]))
        self.assertTrue(gate(after, fail_on="error")["passed"])
        self.check_role(read(OPERANDS), OPERANDS_SITES)
        self.check_role(read(ALIGNMENT), ALIGNMENT_SITES)

    def test_source(self):
        self.check_examples(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_examples(evaluate)

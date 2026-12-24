"""Executable holes following proofs in local assignments and sequential blocks."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source
from tools.callback_boundaries import generate

MIXED = """/-- Check the evidence before loading the next value. -/
def nextCount (check : True → Id Unit) : Nat := Id.run do
  check <| trivial
  return sorry
/-- A proof input can precede a computation in the initializer. -/
def applyCount (compute : Nat → True → Nat) (cert : Nat → True) : Nat :=
  let value := cert sorry |> compute sorry
  value + sorry
/-- The leading proof does not determine the type of the local. -/
def takeValue (f : Nat → True → Nat) : Nat :=
  let value := trivial |> f sorry
  value + 1
/-- Use a different signature in the second member of a local group. -/
def readCount (step : True → Nat) : Nat :=
  let value := step trivial
  let rec offset : Nat := value,
          step (n : Nat) (_h : True) : Nat := n + offset
  step sorry trivial
/-- The next step expects a number, even when the caller uses tactics. -/
def adjusted (n : Nat) : Nat :=
  let inc (x : Nat) := x + n
  inc (by exact sorry)
/-- This callback returns a proof even though its input is a number. -/
def checkValue (cert : Nat → True) (f : Nat → True → Nat) : Nat :=
  have valid := cert sorry
  f sorry valid
"""
POSITIONS = [
    ("nextCount", 4, 10),
    ("applyCount", 7, 38),
    ("applyCount", 8, 11),
    ("takeValue", 11, 29),
    ("readCount", 18, 8),
    ("adjusted", 22, 17),
    ("checkValue", 26, 5),
]


EVIDENCE = """/-- Select a checked reading. -/
def reading (cert : Nat → True) (check : Nat → True → Nat) : Nat :=
  let privateMarker := cert sorry
  check sorry privateMarker
/-- Verify a checked reading. -/
def showReading (cert : Nat → True) (check : Nat → True → Nat) : Nat :=
  have privateMarker := cert sorry
  check sorry privateMarker
/-- Use the result in an explicit check. -/
def explicitReading (cert : Nat → True) (check : Nat → True → Nat) : Nat :=
  let privateMarker : True := cert sorry
  check sorry privateMarker
/-- Use nested proof results within a data computation. -/
def nestedReading (cert : Nat → True) (check : Nat → True → Nat) : Nat :=
  let privateMarker := cert 1; (check sorry privateMarker) + 1
/-- Add an unused local proof. -/
def unusedProof (cert : Nat → True) (check : Nat → True → Nat) : Nat :=
  let privateMarker := cert 1; check sorry trivial
/-- A locally declared proof function. -/
def localProof (f : Nat → True → Nat) : Nat :=
  let cert (x : Nat) : True := trivial
  let privateMarker := cert sorry; f sorry privateMarker
/-- A recursive proof. -/
def recProof (f : Nat → True → Nat) : Nat :=
  let rec cert (x : Nat) : True := trivial
  let privateMarker := cert sorry; f sorry privateMarker
/-- A local proof with more parameters. -/
def partialProof (f : Nat → True → Nat) : Nat :=
  let cert (x y : Nat) : True := trivial
  let privateMarker := cert sorry sorry; f sorry privateMarker
/-- A recursive proof used after its own statement. -/
def recInline (f : Nat → True → Nat) : Nat :=
  let rec cert (x : Nat) : True := trivial
  f sorry (cert sorry)
/-- A proof supplied by another local function. -/
def viaWhere (f : Nat → True → Nat) : Nat :=
  let privateMarker := cert sorry; f sorry privateMarker
where
  cert (x : Nat) : True := trivial
"""

CASES = [("statements", 540, 300), ("pipelines", 830, 420), ("scopes", 750, 300)]


def check_examples_grid(test, read, cases):
    """Compare hand-labeled program sites, including all members of each group."""
    for case, holes, units in cases:
        with test.subTest(case=case):
            text, expected = generate(case, "both")
            test.assertEqual(len(expected), holes)
            baseline = read(text)
            test.assertEqual(baseline["summary"]["units"], units)
            test.assertEqual(coordinates(baseline), expected)
            test.assertFalse(any(d["rule"] in {"COR005", "COR006"} for d in baseline["findings"]))
            if read is source:
                text, expected = generate(case, "proof-tactic")
                changed = read(text, baseline)
                test.assertEqual(coordinates(changed), expected)
                test.assertEqual(changed["score"], baseline["score"])
                test.assertEqual(changed["comparison"]["retained"], len(baseline["findings"]))
                fixed, _ = generate(case, "repair")
                test.assertTrue(gate(read(fixed), fail_on="error")["passed"])


class CallbackBoundaries(unittest.TestCase):
    def check_examples(self, read):
        result = read(MIXED)
        self.assertEqual(coordinates(result), POSITIONS)
        self.assertFalse(any(d["rule"] == "COR006" for d in result["findings"]))
        self.assertFalse(gate(result, fail_on="error")["passed"])
        solved = read(MIXED.replace("sorry", "5").replace("cert 5", "cert sorry"), result)
        self.assertEqual(coordinates(solved), [])
        self.assertGreaterEqual(solved["comparison"]["resolved"], len(POSITIONS))
        self.assertTrue(gate(solved, fail_on="error")["passed"])

    def check_inferred(self, read):
        previous = None
        for proof in ("privateMarker", "renamedEvidence"):
            text = EVIDENCE.replace("privateMarker", proof)
            report = read(text, previous)
            data = coordinates(report)
            # The two extra characters move program arguments only
            # when the renamed proof precedes the call on that line.
            shift = len(proof) - len("privateMarker")
            expected = [
                (4, 9),
                (8, 9),
                (12, 9),
                (15, 39 + shift),
                (18, 38 + shift),
                (22, 38 + shift),
                (26, 38 + shift),
                (30, 44 + shift),
                (34, 5),
                (37, 38 + shift),
            ]
            self.assertEqual([(i, j) for _, i, j in data], expected)
            self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
            for form in ("text", "markdown", "html", "json", "sarif"):
                self.assertNotIn(proof, render(report, form))
            if previous:
                self.assertEqual(report["score"], previous["score"])
                self.assertEqual(report["comparison"]["retained"], len(previous["findings"]))
                self.assertTrue(gate(report, fail_on="error")["passed"])
            previous = report

    def test_source(self):
        self.check_examples(source)
        self.check_inferred(source)
        check_examples_grid(self, source, CASES)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_examples(evaluate)
        self.check_inferred(evaluate)
        check_examples_grid(self, evaluate, CASES)

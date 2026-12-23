"""A comma in a Lean equation can introduce a pattern or a sibling declaration."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.model import Source
from lean_assess.proofs import project
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate, failures

BIT = """/-- Preserve the certified bit. -/
def bit (b : Bool) (_h : True) : Bool := b
"""

GROUPS = (
    BIT
    + """#guard let rec d : Nat → Bool | _ => false, memoA : Nat → True | _ => trivial; bit (d "bad") (memoA 4)
#guard let rec memoB : True := trivial, memoC : True := memoB; bit 1 memoC
#guard let rec memoD : Nat → True | _ => trivial, d : Nat → Bool | _ => false; bit (d "bad") (memoD 4)
#guard let rec memoE : Nat → Nat → True | 0, _ => trivial | n+1, k => memoE n k; bit 1 (memoE 4 2)
#guard by
  let rec d (_n : Nat) := true, memoF : True := trivial
  exact bit (d "bad") memoF
#guard Id.run do
  let rec d (_n : Nat) := true, memoG : True := trivial
  return bit (d "bad") memoG
"""
)
EDIT = GROUPS.replace("memo", "note").replace("n+1, k => noteE n k", "n+1, j => noteE n j")

PROGRAM = (
    BIT
    + """/-- Compute a certified signal. -/
def readBit (n : Nat) : Bool :=
  let rec d (i : Nat) := bit (i == n) (memoA i), memoA : Nat → True | _ => trivial
  d sorry
/-- Compare the two readings. -/
def compareBits (x y : Nat) : Bool :=
  let rec memoB (i j : Nat) : True :=
    match i, j with
    | 0, memoParam => sorry
    | n+1, k => memoB n k
  bit (x == y) (memoB x y)
/-- Return a certificate for two inputs. -/
def equal (x y : Nat) : Bool :=
  let rec memoC : Nat → Nat → True
    | 0, memoIndex => sorry
    | j+1, k => memoC j k
  bit (x == y) (memoC x y)
/-- Leave the result in the first case open. -/
def finish (x y : Nat) : Bool :=
  let rec d : Nat → Nat → Bool
    | 0, _ => sorry
    | j+1, k => d j k,
    memoD : Nat → Nat → True
    | 0, _ => sorry
    | j+1, k => memoD j k
  bit (d x y) (memoD x y)
/-- Return one more observation. -/
def nextReading : Bool := Id.run do
  let rec memoE : Nat → True | _ => sorry
  let x := true
  return bit (x && sorry) (memoE 1)
"""
)

SHADOW = (
    BIT
    + """/-- Read a certified value using a separate callback. -/
def reading (x : Nat) : Bool :=
  let rec evidence (_x : Nat) : True := trivial
  let compute := fun (evidence : Nat → Bool) => (evidence sorry)
  bit (compute (· == x)) (evidence 1)
/-- Keep the outer data operation after a grouped subexpression. -/
def forward (w : Nat → Nat) : Nat :=
  let _ := (let rec w : True := trivial; bit true w)
  (w sorry)
"""
)


def holes(report):
    return [(d["line"], d["declaration"]) for d in report["findings"] if d["rule"] == "COR001"]


def tokens(code):
    p = project(Source("Check.lean", code))
    return [[t.value for t in u.tokens] for u in p.units + p.guards]


class LocalGroups(unittest.TestCase):
    def assert_program(self, report):
        self.assertEqual(holes(report), [(6, "readBit"), (23, "finish"), (33, "nextReading")])
        for form in ("json", "text", "html", "markdown", "sarif"):
            self.assertNotIn("memo", render(report, form))

    def test_source_patterns_mutual_references_and_continuations(self):
        report = assess({"Program.lean": PROGRAM})
        self.assert_program(report)
        self.assertNotIn("memo", str(tokens(PROGRAM)))
        self.assertEqual(tokens(PROGRAM), tokens(PROGRAM.replace("memo", "another")))

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_rejected_header_still_uses_source_boundaries(self):
        # The standard library already declares measure, so Lean skips this body.
        invalid = PROGRAM.replace("nextReading", "measure")
        report = evaluate(invalid)
        self.assertEqual([d["line"] for d in report["findings"] if d["rule"] == "COR006"], [30])
        self.assertIn((33, "measure"), holes(report))
        self.assertNotIn("memoE", render(report, "json"))

    def test_source_erases_just_proof_members(self):
        original = tokens(GROUPS)
        self.assertEqual(original, tokens(EDIT))
        self.assertEqual(original[1], original[3])
        self.assertEqual(original[2], ["#guard", "bit", "1"])
        self.assertNotIn("memo", str(original))
        self.assertIn("d", original[1])

    def test_source_shadowing_does_not_suppress_data(self):
        self.assertEqual(holes(assess({"Signal.lean": SHADOW})), [(6, "reading"), (11, "forward")])

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler_keeps_each_real_hole_and_recognizes_hidden_uses(self):
        report = evaluate(PROGRAM)
        self.assert_program(report)
        self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
        self.assertEqual(holes(evaluate(SHADOW)), [(6, "reading"), (11, "forward")])

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_editing_only_proofs_keeps_the_failed_assertions(self):
        original = evaluate(GROUPS)
        renamed = evaluate(EDIT, original)
        for report in (original, renamed):
            self.assertEqual(failures(report), [(i, 1) for i in (3, 4, 5, 6, 7, 10)])
            self.assertNotIn("unconfirmed_checks", report["summary"])
        self.assertEqual(renamed["comparison"]["retained"], 6)
        self.assertTrue(gate(renamed, fail_on="error")["passed"])
        changed = evaluate(EDIT.replace('"bad"', '"other"'), renamed)
        self.assertEqual(changed["comparison"]["new"], 4)
        self.assertEqual(changed["comparison"]["resolved"], 4)
        self.assertFalse(gate(changed, fail_on="error")["passed"])

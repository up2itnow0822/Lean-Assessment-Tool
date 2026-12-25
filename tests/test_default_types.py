"""Partial calls where a type argument inside a later domain retains a default."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

INFERRED = (
    "(k) = 7",
    "(((k))) = 7",
    "(k : Nat) = 7",
    "((k : Nat) : Nat) = 7",
    "(id k) = 7",
    "@id _ k = 7",
    "_root_.id k = 7",
    "(k |> id) = 7",
    "Eq (k) 7",
    "_root_.Eq (k) 7",
    "@Eq _ k 7",
    "Eq (α := _) k 7",
    "Eq 7 k",
    "LT.lt (k) 8",
    "(k < 9) ∧ True",
    "True ∧ k = 7",
    "False ∨ (k) = 7",
    "¬ (k ≤ 6)",
    "decide (k = 7) = true",
    "(k + 1) = 8",
    "8 = 1 + k",
    "Nat.succ (k + 1) = 9",
    "k / 2 = 3",
    "k % 2 = 1",
    "k ^ 2 = 49",
    "min (k) 8 = 7",
    "max 4 k = 7",
    "(k == 7) = true",
    "some k = some 7",
    "(k, 7) = (7, 7)",
    "[k] = [7]",
    "(let x := k; x) = 7",
    "(fun z => z = 7) k",
    "(fun z => 7 = z) k",
)
PROOF_INPUTS = (
    "(k) = k",
    "(k : True) = k",
    "Eq (k) k",
    "Eq (α := _) (k) k",
    "@Eq _ (k) k",
    "id k = k",
    "_root_.id k = k",
    "(let x := k; x) = k",
)
EXPLICIT = (
    "@Eq Nat (k) k",
    "Eq (α := Nat) k k",
    "Nat.succ k = Nat.succ k",
    "Nat.add (k) 1 = Nat.add k 1",
    "Nat.succ (id k) = Nat.succ k",
    "@id Nat k = k",
    "(show Nat from k) = k",
    "(id k : Nat) = k",
)

PRIVATE = "(by let _reviewNote := costCode; exact sorry)"
VALUE = "(by exact sorry)"


def charges():
    lines = ["set_option linter.unusedVariables false", "def costCode := 7"]
    holes = []
    types = INFERRED + PROOF_INPUTS + EXPLICIT
    for i, condition in enumerate(types):
        if condition in PROOF_INPUTS:
            first, last = "True", "Nat"
            evidence = "(rfl : True.intro = True.intro)"
            inputs = VALUE
        elif condition in EXPLICIT:
            first, last = "Nat", "True"
            evidence = "rfl"
            inputs = VALUE + " " + PRIVATE
        else:
            first, last = "Nat", "True"
            evidence = "(by decide : " + condition.replace("k", "7") + ")"
            inputs = PRIVATE
        lines.extend(
            [
                f"def fee{i} (n : {first}) (k : {first} := n) (ok : {condition}) (last : {last}) := 7",
                f"def bill{i} : Nat :=",
                f"  let run := fee{i} (ok := {evidence})",
                f"  run {inputs}",
            ]
        )
        if VALUE in inputs:
            holes.append((len(lines), lines[-1].index("sorry") + 1))
        lines.append(f"#guard bill{i} == 7")
    return "\n".join(lines) + "\n", holes, len(types)


ISSUED = """set_option linter.unusedVariables false
def quote (n : Nat) (k : Nat := n) (same : (k) = 7) (permit : True) := n + k
def lookup := 11
def total : Nat :=
  let check := quote (same := (rfl : 7 = 7))
  check (by let _reviewNote := lookup; trivial)
#guard total == 14
"""

PURCHASE = """set_option linter.unusedVariables false
def quote (p : True) (ok : optParam True p) (same : (ok) = True.intro) (fee : Nat) := fee
def lookup := 11
def total : Nat :=
  let check := quote (same := (rfl : True.intro = True.intro))
  check (by exact lookup)
#guard total == 11
"""


def source(text, baseline=None, policy=None):
    return assess({"Readings.lean": text}, policy, baseline)


class Expressions(unittest.TestCase):
    def decisions(self, read):
        code, holes, checks = charges()
        self.assertEqual((len(holes), checks), (16, 50))
        for text, expected in ((code, holes), (code.replace(VALUE, "7"), [])):
            result = read(text)
            self.assertEqual(locations(result), expected)
            self.assertEqual(result["summary"]["checks"], checks)
            self.assertEqual(result["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(result, fail_on="error")["passed"], not expected)
            for targets in references(result).values():
                self.assertNotIn("costCode", targets)
            for kind in ("text", "json", "html", "markdown", "sarif"):
                self.assertNotIn("_reviewNote", render(result, kind))

    def completed(self, read):
        for text, score, links in ((ISSUED, 100, ["quote"]), (PURCHASE, 97, ["lookup", "quote"])):
            result = read(text, policy=Policy(dependencies=1))
            self.assertEqual(locations(result), [])
            self.assertEqual(result["summary"]["checks"], 1)
            self.assertEqual(result["summary"]["uncertain_regions"], 0)
            self.assertEqual(references(result)["total"], links)
            self.assertEqual(result["score"]["dimensions"]["cohesion"], score)
            self.assertEqual(gate(result, thresholds={"cohesion": 100})["passed"], score == 100)
            self.assertNotIn("_reviewNote", render(result, "json"))

    def comparison(self, read):
        before = read(ISSUED.replace("(k) = 7", "k = 7"))
        edit = read(ISSUED.replace("trivial", "exact sorry"), baseline=before)
        self.assertEqual(before["score"], edit["score"])
        self.assertTrue(gate(edit, fail_on="error")["passed"])
        self.assertNotIn("_reviewNote", render(edit, "html"))
        broken = read(PURCHASE.replace("exact lookup", "exact sorry"), baseline=read(PURCHASE))
        errors = [
            (f["rule"], f["line"], f["column"])
            for f in broken["findings"]
            if f["severity"] == "error"
        ]
        expected = [("COR001", 6, 19)]
        if read is evaluate:
            # Evaluating total also forces the missing value in the guard.
            expected.append(("COR011", 7, 1))
        self.assertEqual(errors, expected)
        self.assertFalse(gate(broken, fail_on="error")["passed"])

    def test_source(self):
        self.decisions(source)
        self.completed(source)
        self.comparison(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.decisions(evaluate)
        self.completed(evaluate)
        self.comparison(evaluate)

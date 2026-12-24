"""The two spellings of the ordinary lambda arrow have identical meaning."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

SAMPLE = """def keep (n : Nat) (_ok : n < 8) : Nat := n
def choose (pn : Bool → Nat) (n : Nat) : Bool → Bool :=
  fun p ↦ if pn p < n then true else false
def inside : Nat → Nat := fun n ↦ keep n (by sorry)
def missing : Nat → Nat := fun _ ↦ by sorry
def consumer : ((n : Nat) → n < 8 → Nat) → Nat :=
  λ (f : (n : Nat) → n < 8 → Nat) ↦ f 3 sorry
def select : Nat → Nat → Bool → Nat :=
  fun true false b ↦ if b then true else false
theorem hidden : ∀ b : Bool, b = b := fun b ↦ by sorry
#guard choose (fun _ ↦ 3) 5 true
#guard !choose (fun _ ↦ 7) 5 false
#guard inside 5 == 5
#guard consumer keep == 3
#guard select 13 23 true == 13
#guard select 13 23 false == 23
"""


def source(text: str):
    return assess({"Readings.lean": text})


class LambdaArrowTests(unittest.TestCase):
    def check_pair(self, read):
        results = []
        for arrow in ("↦", "=>"):
            text = SAMPLE.replace("↦", arrow)
            report = read(text)
            rows = [
                d
                for d in report["findings"]
                if d["severity"] == "error" or d["rule"].startswith("CON")
            ]
            self.assertEqual(
                [(d["rule"], d["line"]) for d in rows],
                [("COR001", 5), ("CON001", 3)],
            )
            for row, token in zip(rows, ("sorry", "if"), strict=True):
                self.assertEqual(row["column"], text.splitlines()[row["line"] - 1].index(token) + 1)
                self.assertIn(arrow, row["excerpt"])
            self.assertEqual(report["summary"]["checks"], 6)
            self.assertEqual(report["summary"]["proofs_excluded"], 1)
            results.append((report["summary"], report["score"]))
        self.assertEqual(*results)

    def test_sources(self):
        self.check_pair(source)

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_elaborated(self):
        self.check_pair(evaluate)

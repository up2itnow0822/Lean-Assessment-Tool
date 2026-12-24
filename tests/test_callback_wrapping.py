"""Keep continuation lines inside their term, even when they are outdented."""

import shutil
import unittest

from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source

CASES = [("wrapped", 484, 484)]
SAMPLE = """/-- Combine both masks before committing the selection. -/
def commit (step : Nat → True → Nat) (a b : Nat) (ok : Bool) : Nat := Id.run do
  let n := let m := a |||
    b; if ok then step m
      sorry else a
  return n + sorry
/-- Combine bits without changing control flow. -/
def masks (a b : Nat) : Nat := (a ||| b) &&& (a ^^^ b) <<< 1 >>> 1
/-- Boolean operators can skip evaluation of an operand. -/
def enabled (a b c : Bool) : Bool := a || b && c
"""


class WrappedInitializers(unittest.TestCase):
    def check_wrapping(self, read):
        before = read(SAMPLE)
        self.assertEqual(coordinates(before), [("commit", 6, 14)])
        units = before["files"][0]["declarations"]
        self.assertEqual([unit["decisions"] for unit in units], [1, 0, 2])
        after = read(SAMPLE.replace("True →", "Nat →"))
        self.assertEqual(coordinates(after), [("commit", 5, 7), ("commit", 6, 14)])
        check_examples_grid(self, read, CASES)

    def test_source(self):
        self.check_wrapping(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_wrapping(evaluate)

"""Closing bars, patterns, and command quotations have different roles."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

SCALE = """import Lean
namespace Scale
scoped notation:max "|" arg "|" => Nat.succ arg
end Scale
open scoped Scale
def ticket := 3
def early := |ticket|
def allowed (n : Nat) : Prop := n = early
example : allowed 4 := by rfl
def late := |ticket + 1|
def due : Nat := sorry
def trial := | ticket|
example : 4 = trial := by rfl
def remaining : Nat :=
  |ticket +
    4|
theorem amount : remaining = 8 := rfl
def choose (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 3
def syntaxValue : Lean.MacroM Lean.Syntax := do
  let quoted ← `(Lean.Parser.Command.definition|
    def quotedOnly : Nat := sorry)
  return quoted.raw
#guard choose true == 1
#guard remaining == 8
#guard early == 4
#guard late == 5
#guard trial == 4
"""


class ClosingBar(unittest.TestCase):
    def compare(self, report):
        self.assertEqual(report["summary"]["checks"], 5)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        file = report["files"][0]
        self.assertEqual(file["proof_ranges"], [[9, 9], [13, 13], [17, 17]])
        declarations = {u["name"]: u["end_line"] for u in file["declarations"]}
        self.assertEqual(
            declarations,
            {
                "<notation>": 3,
                "ticket": 6,
                "early": 7,
                "allowed": 8,
                "late": 10,
                "due": 11,
                "trial": 12,
                "remaining": 16,
                "choose": 21,
                "syntaxValue": 25,
            },
        )
        errors = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        self.assertEqual(errors, [(11, 18, "COR001")])

    def test_source(self):
        self.compare(assess({"Tickets.lean": SCALE}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate(SCALE))

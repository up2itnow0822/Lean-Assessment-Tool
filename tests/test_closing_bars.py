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


OPENED = """namespace Scale
scoped notation:max "|" arg "|" => Nat.succ arg
end Scale
namespace Account
def Positive (n : Nat) : Prop := n > 0
end Account
open scoped Scale
namespace Receipt
def ticket := 3
def early := |ticket|
open Account
example : Positive early := by sorry
def later := | ticket|
section
variable (fee : Nat)
def gross := |fee|
end
def rest := |ticket|
end Receipt
def flat := 8
def cost := flat + Receipt.early
def counted := |cost|
namespace Return
  def fixed := |cost|
  open Account
  example : Positive fixed := by sorry
  def grouped := (|cost|)
end Return
def next := |cost|
#eval next
def certified := |cost|
open Account in
example : Positive certified := by sorry
def finalCost := |cost|
#guard finalCost == 13
#guard Receipt.gross 2 == 3
"""


class ClosingBarScopes(unittest.TestCase):
    def compare(self, report):
        file = report["files"][0]
        self.assertEqual(file["proof_ranges"], [[12, 12], [26, 26], [33, 33]])
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertFalse(report["summary"]["uncertain_regions"])
        self.assertFalse([item for item in report["findings"] if item["severity"] == "error"])
        self.assertEqual(
            {u["name"]: u["end_line"] for u in file["declarations"] if u["kind"] == "def"},
            {
                "Account.Positive": 5,
                "Receipt.ticket": 9,
                "Receipt.early": 10,
                "Receipt.later": 13,
                "Receipt.gross": 16,
                "Receipt.rest": 18,
                "flat": 20,
                "cost": 21,
                "counted": 22,
                "Return.fixed": 24,
                "Return.grouped": 27,
                "next": 29,
                "certified": 31,
                "finalCost": 34,
            },
        )

    def test_directives(self):
        self.compare(assess({"Receipt.lean": OPENED}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_directives_trusted(self):
        self.compare(evaluate(OPENED))


UNITS = """namespace Scale
scoped notation:max "|" arg "|" => Nat.succ arg
end Scale
open scoped Scale
abbrev Units := Nat
namespace Depot
abbrev Units := True
def price := 2
def total := |price|
end Depot
def due : Units := by sorry
"""


class ClosingBarAlias(unittest.TestCase):
    def compare(self, report):
        self.assertFalse(report["files"][0]["proof_ranges"])
        self.assertEqual(
            [
                (d["declaration"], d["line"], d["column"], d["rule"])
                for d in report["findings"]
                if d["severity"] == "error"
            ],
            [("due", 11, 23, "COR001")],
        )

    def test_root_alias(self):
        self.compare(assess({"Charge.lean": UNITS}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_root_alias_trusted(self):
        self.compare(evaluate(UNITS))

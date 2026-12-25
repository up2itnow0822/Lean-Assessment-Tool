"""A default keeps the lexical binding from its own declaration."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

ORDERS = """set_option linter.unusedVariables false
def baseValue := 7
def debit (value : Nat) (cost : Nat := value) (value : True) (ok : cost = 7) := cost + 1
def ship (signed : True) (sent : True := signed) (signed : Nat) (ok : sent = True.intro) := 7
def pay (n : Nat) (a : Nat := n) (b : Nat := a) (ok : b = b) (issued : True) := 7
def flat (n : Nat) (cost : Nat := n) (ok : @Eq Nat cost cost) (issued : True) := 7
def billed : Nat :=
  let run := debit (ok := (rfl : 7 = 7))
  run (by let _memo := baseValue; exact sorry)
def posted : Nat :=
  let run := ship (ok := (rfl : True.intro = True.intro))
  run (by exact sorry)
def paid : Nat :=
  let run := pay (ok := rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def directly : Nat :=
  let run := flat (ok := rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def held : Nat :=
  let delayed := flat
  let run := delayed (ok := (rfl : 7 = 7))
  run (by let _memo := baseValue; exact sorry)
def supplied : Nat :=
  let delayed := flat (cost := 7)
  let run := delayed (ok := rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def savedChain : Nat :=
  let delayed := pay
  let run := delayed (ok := (rfl : 7 = 7))
  run (by let _memo := baseValue; exact sorry)
def bound : Nat :=
  let delayed := @flat
  let run := delayed (ok := rfl)
  run (by exact sorry) (by let _memo := baseValue; exact sorry)
def onSite : Nat :=
  let rate (n : Nat) (fee : Nat := n) (n : True) (ok : fee = 7) := 7
  let issue := rate (ok := (rfl : 7 = 7))
  issue (by let _memo := baseValue; exact sorry)
def localValue : Nat :=
  let value (n : True) (ok : optParam True n) (n : Nat) (seen : ok = True.intro) := 7
  let use := value (seen := (rfl : True.intro = True.intro))
  use (by exact sorry)
#guard billed == 8
#guard posted == 7
#guard paid == 7
#guard directly == 7
#guard held == 7
#guard supplied == 7
#guard savedChain == 7
#guard bound == 7
#guard onSite == 7
#guard localValue == 7
"""


def source(code):
    return assess({"Orders.lean": code})


class DefaultBindings(unittest.TestCase):
    def compare(self, read):
        holes = [(12, 17), (15, 17), (18, 17), (26, 17), (34, 17), (42, 17)]
        for text, expected in ((ORDERS, holes), (ORDERS.replace("(by exact sorry)", "7"), [])):
            report = read(text)
            self.assertEqual(locations(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], 10)
            self.assertEqual(gate(report, fail_on="error")["passed"], not expected)
            for targets in references(report).values():
                self.assertNotIn("baseValue", targets)
            for kind in ("html", "json", "text", "markdown", "sarif"):
                self.assertNotIn("_memo", render(report, kind))

    def test_source(self):
        self.compare(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)

    def test_imported_partial_functions_in_both_file_orders(self):
        library = """module
public def debit (v : Nat) (cost : Nat := v) (v : True) (ok : cost = 7) := cost + 1
public def send (p : True) (flag : True := p) (p : Nat) (ok : flag = True.intro) := 7
public def bill := debit (ok := (rfl : 7 = 7))
public def ship := send (ok := (rfl : True.intro = True.intro))
"""
        client = """import Charges
def cost := bill (by let _memo := 3; exact sorry)
def count := ship (by exact sorry)
#guard cost == 8
"""
        files = [("Charges.lean", library), ("Orders.lean", client)]
        for order in (files, reversed(files)):
            report = assess(dict(order))
            self.assertEqual(locations(report), [(3, 29)])
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertNotIn("_memo", render(report, "json"))

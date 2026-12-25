"""A receiver type remains usable across aliases and local tactic bindings."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

GROUPS = """structure Meter where
  start : Nat
def Meter.fee (m : Meter) (_ : True) (n : Nat) := m.start + n
def Meter.running (m : Meter) := m.start + 1
def True.rebate (_ : True) (n : Nat) := n + 1
def take (x : Meter) := (by let tmp := x; exact tmp : Meter).running
def meterCost (x : Meter) :=
  (by let tmp := x; exact tmp : Meter).fee (by let _docProof := 1; exact sorry) (by exact sorry)
def gross := (6 : Nat) + (by let _receipt := 10; exact sorry : True).rebate (by exact sorry)
def grossWrap := (6 : Nat) + ((by let _receipt := 11; exact sorry) : True).rebate (by exact sorry)
def checkFee (x : Meter) :=
  (by let tmp := x; exact tmp : Meter).fee (by trivial) (by exact 3)
#guard checkFee ⟨7⟩ == 10
#guard take ⟨8⟩ == 9
"""

ALIASES = """def True.rebate (_ : True) (n : Nat) := n + 1
abbrev Paid := True
abbrev Cleared := Paid
def afterPay (h : Paid) := h.rebate (by exact sorry)
def onClear (h : Cleared) := h.rebate (by exact sorry)
def fee2 := (by let _receipt := 14; exact sorry : Paid).rebate (by exact sorry)
def fee3 := (by let _receipt := 14; exact sorry : Cleared).rebate (by exact sorry)
def Verified (n : Nat) := n < 100
def Verified.discount {n : Nat} (_ : Verified n) (amount : Nat) := amount - n
abbrev Identified := Verified
def owed (h : Identified 8) := h.discount (by exact sorry)
def charge (h : Identified 8) := h.discount (by exact 11)
def Cleared.rebate (_ : Cleared) (_ : True) := 7
def explicit (h : Cleared) := h.rebate (by let _receipt := 14; exact sorry)
#guard charge (by show 8 < 100; decide) == 3
#guard explicit True.intro == 7
"""

PACKAGES = """structure Boxed where
  qty : Nat
def Boxed.price (b : Boxed) (n : Nat) := b.qty * n
abbrev Package := Boxed
abbrev Carton := Package
def invoice (p : Carton) := p.price (by exact sorry)
def copied (p : Carton) := (by let tmp : Boxed := p; exact tmp : Package).price (by exact sorry)
def Package.price (b : Package) (_ok : True) := b.qty + 2
def authorized (p : Carton) := p.price (by let _proofKey := 3; exact sorry)
#guard authorized ⟨1⟩ == 3
"""


def scan(text):
    return assess({"Receipts.lean": text})


class AliasReceivers(unittest.TestCase):
    def check_result(self, report, expected, secrets):
        self.assertEqual(locations(report), expected)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        for kind in ("json", "html", "text", "markdown", "sarif"):
            rendered = render(report, kind)
            for marker in secrets:
                self.assertNotIn(marker, rendered)
        return references(report)

    def check_groups(self, reader):
        report = reader(GROUPS)
        graph = self.check_result(report, [(8, 91), (9, 87), (10, 93)], ["_docProof", "_receipt"])
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(graph["meterCost"], ["Meter", "Meter.fee"])
        self.assertEqual(graph["checkFee"], graph["meterCost"])
        self.assertEqual(graph["take"], ["Meter", "Meter.running"])
        self.assertEqual(graph["gross"], ["True.rebate"])
        self.assertEqual(graph["grossWrap"], graph["gross"])

    def check_aliases(self, reader):
        report = reader(ALIASES)
        graph = self.check_result(
            report, [(4, 47), (5, 49), (6, 74), (7, 77), (11, 53)], ["_receipt"]
        )
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(graph["afterPay"], ["Paid", "True.rebate"])
        self.assertEqual(graph["onClear"], ["Cleared", "True.rebate"])
        self.assertEqual(graph["fee2"], ["True.rebate"])
        self.assertEqual(graph["fee3"], graph["fee2"])
        self.assertEqual(graph["owed"], ["Identified", "Verified.discount"])
        self.assertEqual(graph["charge"], graph["owed"])
        self.assertEqual(graph["explicit"], ["Cleared", "Cleared.rebate"])

    def check_packages(self, reader):
        report = reader(PACKAGES)
        graph = self.check_result(report, [(6, 47), (7, 91)], ["_proofKey"])
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertEqual(graph["invoice"], ["Boxed.price", "Carton"])
        self.assertEqual(graph["copied"], ["Boxed", "Boxed.price", "Carton", "Package"])
        self.assertEqual(graph["authorized"], ["Carton", "Package.price"])

    def test_source(self):
        self.check_groups(scan)
        self.check_aliases(scan)
        self.check_packages(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_groups(evaluate)
        self.check_aliases(evaluate)
        self.check_packages(evaluate)

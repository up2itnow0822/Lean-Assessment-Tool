"""A conventional proof spelling can denote a value or a proof at each use."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

BINDINGS = """def fee := 5
def direct (trivial : Nat) := open Nat in trivial + (sorry : Nat)
def outer (rfl : Nat) := open Nat in rfl + (sorry : Nat)
def plain (trivial : Nat) := trivial + (sorry : Nat)
def localCost (trivial : Nat) : Nat :=
  let subtotal := open Nat in trivial + (sorry : Nat)
  subtotal
def label (trivial : Nat) := open Nat in «trivial» + (sorry : Nat)
def raw (trivial : Nat) := open Nat in trivial
def closed (trivial : Nat) := trivial + fee
def quoted («trivial» : Nat) := open Nat in trivial + fee
def underLet : Nat := let trivial := 1; let extra := open Nat in trivial + fee; extra
def underHave : Nat := have rfl := 1; let extra := open Nat in rfl + fee; extra
def lam : Nat → Nat := fun trivial => let extra := open Nat in trivial + fee; extra
def pat (x : Option Nat) : Nat :=
  match x with
  | some trivial => let n := open Nat in trivial + fee; n
  | none => 0
def price (n : Nat) : Nat :=
  let sum (trivial : Nat) := open Nat in trivial + (sorry : Nat)
  sum n
def marked (n : Nat) : Nat :=
  let rec cost (trivial : Nat) := trivial + (sorry : Nat)
  cost n
namespace Rates
def trivial := 7
def rate := open Nat in trivial + (sorry : Nat)
def live := open Nat in trivial + fee
def True.intro := 7
def label := open Nat in True.intro + (sorry : Nat)
end Rates
section
variable (rfl : Nat)
def sectionRate := open Nat in rfl + (sorry : Nat)
end
def evidence := open Nat in trivial
def evidenceBody := open Nat in (trivial)
def saved (trivial : True) := open Nat in trivial
def savedLabel := open Nat in True.intro
def savedEq := open Nat in Eq.refl fee
def explicit := open Nat in show True from trivial
def tagged (trivial : Nat) := open Nat in _root_.trivial
def held : Nat := let trivial : True := (by sorry); let e := open Nat in trivial; 1
def done : Nat := let e := open Nat in True.intro; 2
#guard raw 4 == 4
#guard closed 3 == 8
#guard quoted 1 == 6
#guard underLet == 6
#guard underHave == 6
#guard lam 2 == 7
#guard pat (some 3) == 8
#guard Rates.live == 12
#guard held == 1
#guard done == 2
"""


class ProofNames(unittest.TestCase):
    def compare(self, report):
        f = report["files"][0]
        locations = {
            (d["declaration"], d["line"], d["column"], d["rule"])
            for d in report["findings"]
            if d["severity"] == "error"
        }
        self.assertEqual(
            locations,
            {
                ("direct", 2, 54, "COR001"),
                ("outer", 3, 45, "COR001"),
                ("plain", 4, 41, "COR001"),
                ("localCost", 6, 42, "COR001"),
                ("label", 8, 55, "COR001"),
                ("price", 20, 53, "COR001"),
                ("marked", 23, 46, "COR001"),
                ("Rates.rate", 27, 36, "COR001"),
                ("Rates.label", 30, 40, "COR001"),
                ("sectionRate", 34, 39, "COR001"),
            },
        )
        self.assertEqual(f["proof_ranges"], [[i, i] for i in range(36, 43)])
        names = {u["name"]: u["references"] for u in f["declarations"]}
        for key in ("closed", "quoted", "underLet", "underHave", "lam", "pat"):
            self.assertEqual(names[key], ["fee"], key)
        self.assertEqual(names["Rates.live"], ["Rates.trivial", "fee"])
        self.assertEqual(names["Rates.rate"], ["Rates.trivial"])
        self.assertEqual(names["Rates.label"], ["Rates.True.intro"])
        self.assertIn("raw", names)
        self.assertEqual(report["summary"]["checks"], 10)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])

    def test_source(self):
        self.compare(assess({"Fares.lean": BINDINGS}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate(BINDINGS))

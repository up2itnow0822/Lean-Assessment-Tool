"""Each binder default sees earlier parameters and its own local bindings."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

FARES = """namespace Depot
def fee : Nat := 11
def amount (n : Nat := let fee := 2; fee) := n
def viaLambda (n : Nat := (fun fee : Nat => fee) 2) := n
def onlyLabel (n : Nat := let fee := 2; 7) := n
def byLabel (n : Nat := by let fee := 2; exact fee) := n
def real (n : Nat := fee) := n
def useFee : Nat := let fee := 2; fee
def dep (n : Nat := fee + (let fee := 2; fee)) := n
def before (fee : Nat := fee) := fee
def useOnly (fee : Nat) (n : Nat := fee) := n
def localMatch (n : Nat := match some 2 with | some fee => fee | _ => 0) := n
def proofParam (_h : True := by let fee := 2; trivial) := 0
end Depot
open Depot
def outsideAmount (n : Nat := let fee := 2; fee) := n
def outsideLambda (n : Nat := (fun fee : Nat => fee) 2) := n
def outsideReal (n : Nat := fee) := n
#guard Depot.amount == 2
#guard Depot.viaLambda == 2
#guard Depot.onlyLabel == 7
#guard Depot.byLabel == 2
#guard Depot.real == 11
#guard Depot.useFee == 2
#guard Depot.dep == 13
#guard Depot.before == 11
#guard Depot.useOnly 7 == 7
#guard Depot.localMatch == 2
#guard Depot.proofParam == 0
#guard outsideAmount == 2
#guard outsideLambda == 2
#guard outsideReal == 11
"""

ROOT = """def tax : Nat := 6
def direct (tax : Nat := tax) := tax
def earlier (cost : Nat := tax) (tax : Nat := 2) := cost + tax
def later (tax : Nat := 2) (cost : Nat := tax) := cost + tax
def inLocal (cost : Nat := let tax := 3; tax) := cost
def mixed (cost : Nat := let tax := tax; tax) := cost
def guarded (_h : tax = 6 := by rfl) := 1
#guard direct == 6
#guard earlier == 8
#guard later == 4
#guard inLocal == 3
#guard mixed == 6
#guard guarded == 1
"""


class DefaultScope(unittest.TestCase):
    def check(self, reader):
        cases = [
            (FARES, 14, "Depot.fee", {"Depot.real", "Depot.before", "Depot.dep", "outsideReal"}),
            (ROOT, 6, "tax", {"direct", "earlier", "mixed", "guarded"}),
        ]
        for source, checks, target, expected in cases:
            with self.subTest(name=target):
                r = reader(source)
                self.assertEqual(r["summary"]["checks"], checks)
                self.assertFalse(r["summary"].get("unconfirmed_checks"))
                self.assertFalse([f for f in r["findings"] if f["severity"] == "error"])
                ds = r["files"][0]["declarations"]
                self.assertEqual(
                    {d["name"]: d["references"] for d in ds if d["references"]},
                    {name: [target] for name in expected},
                )

    def test_source(self):
        self.check(lambda text: assess({"Defaults.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.check(evaluate)

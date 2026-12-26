"""A program can use a later declaration only in the same mutual block."""

import shutil
import unittest

from lean_assess.engine import assess
from tests.test_assertions import evaluate
from tests.test_signature_order import references

MODULE = """namespace Notes
theorem id : True := True.intro
end Notes
namespace Shipping
def surcharge : Nat := 4
def charge (n : Nat) : Nat := id n + surcharge
def id (n : Nat) := n + 1
def quote (n : Nat) : Nat := id n + surcharge
end Shipping
#guard Shipping.charge 10 == 14
#guard Shipping.quote 10 == 15

mutual
  def evenStore (n : Nat) : Bool :=
    match n with
    | 0 => true
    | k+1 => oddStore k
  def oddStore (n : Nat) : Bool :=
    match n with
    | 0 => false
    | k+1 => evenStore k
end
def bump (n : Nat) := n
namespace Routes
def early := bump 7
def bump (n : Nat) := n + 1
def late := bump 7
end Routes
#guard evenStore 8
#guard oddStore 3
#guard Routes.early == 7
#guard Routes.late == 8

namespace Fares
def Option := 12
def tryAmount := Option.some 3
def fee := Option + 3
def String := 4
def raw (p : String.Pos.Raw) := p.byteIdx
end Fares
#guard Fares.tryAmount == some 3
#guard Fares.fee == 15
"""

EXPECTED = {
    "Shipping.surcharge": [],
    "Shipping.charge": ["Shipping.surcharge"],
    "Shipping.id": [],
    "Shipping.quote": ["Shipping.id", "Shipping.surcharge"],
    "evenStore": ["oddStore"],
    "oddStore": ["evenStore"],
    "bump": [],
    "Routes.early": ["bump"],
    "Routes.bump": [],
    "Routes.late": ["Routes.bump"],
    "Fares.Option": [],
    "Fares.tryAmount": [],
    "Fares.fee": ["Fares.Option"],
    "Fares.String": [],
    "Fares.raw": [],
}


class DeclarationOrder(unittest.TestCase):
    def check(self, read):
        first = read(MODULE)
        second = read(MODULE.replace("theorem id", "theorem dx"))
        for r in [first, second]:
            self.assertFalse([f for f in r["findings"] if f["severity"] == "error"])
            self.assertEqual(references(r), EXPECTED)
            self.assertEqual(r["summary"]["checks"], 8)
            self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertEqual(first["score"], second["score"])

    def test_source(self):
        self.check(lambda text: assess({"Shipment.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)

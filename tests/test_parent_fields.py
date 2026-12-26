"""Explicit and named parents resolve different sets of fields."""

import shutil
import unittest

from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_init_shapes import expected_sites
from tests.test_signature_order import locations, references

DRAFT = """def recordId := 17
structure Seat where
  count : Nat
  allowed : True
structure Booking extends Seat where
  paid : True
  fare : Nat
def reserve (b : Booking) := b.count + b.fare
structure PaidTrip extends pass : Booking where
  extra : Nat
class Vehicles where
  cars : Nat
class Ledger extends Vehicles where
  balanced : True
  buses : Nat
def peak : Booking := ⟨⟨◇, ◆⟩, ◆, ◇⟩
def route : Booking := { toSeat := {count := ◇, allowed := ◆}, paid := ◆, fare := ◇ }
instance lodge : Ledger := {toVehicles := ⟨◇⟩, balanced := ◆, buses := ◇}
def line : PaidTrip := { pass := {count := ◇, allowed := ◆, paid := ◆, fare := ◇}, extra := ◇ }
def checkPaid : PaidTrip := ⟨⟨⟨◇, ◆⟩, ◆, ◇⟩,◇⟩
def checkout := Booking.mk ⟨◇,◆⟩ ◆ ◇
"""
PROOF = "(let _approvalOnly := recordId; sorry)"
CHECKS = """#guard reserve peak == 8
#guard reserve route == 8
#guard lodge.cars + lodge.buses == 8
#guard reserve line.pass + line.extra == 12
#guard reserve checkPaid.pass + checkPaid.extra == 12
#guard reserve checkout == 8
"""

STEPS = """def privateStamp := 5
structure Line where
  price : Nat
structure Fare extends Line where
  confirmed : True
  charge : Nat
def commute : Fare where
  price := 7
  confirmed := by skip; have _receipt := privateStamp; trivial
  charge := (by exact sorry)
def single : Fare where
  confirmed := by skip; trivial
  price := (by exact sorry)
  charge := 4
def both : Fare where
  confirmed := by skip; trivial
  charge := 4
  price := 7
"""

UNKNOWN = """structure Base where
  cost : Nat
structure Daily extends Base where
  bill : External.Valid cost
def absent : Daily where
  cost := (by exact sorry)
  bill := by exact sorry
"""


class ParentFields(unittest.TestCase):
    def verify(self, read):
        draft = DRAFT.replace("◇", "(by exact sorry)").replace("◆", PROOF)
        clean = draft.replace("(by exact sorry)", "4").replace(PROOF, "True.intro") + CHECKS
        fixed = read(clean)
        self.assertEqual(locations(fixed), [])
        self.assertEqual(fixed["summary"]["checks"], 6)
        result = read(draft, fixed)
        self.assertEqual(len(expected_sites(draft)), 14)
        self.assertEqual(locations(result), expected_sites(draft))
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_approvalOnly", render(result, "json"))
        self.assertFalse(any("recordId" in links for links in references(result).values()))
        proofs = read(STEPS)
        self.assertEqual(locations(proofs), expected_sites(STEPS))
        self.assertNotIn("_receipt", render(proofs, "html"))
        self.assertEqual(references(proofs)["commute"], ["Fare"])

    def test_missing_domain_is_unresolved(self):
        result = source(UNKNOWN)
        self.assertEqual(locations(result), [(6, 21)])
        self.assertGreater(result["summary"]["uncertain_regions"], 0)

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

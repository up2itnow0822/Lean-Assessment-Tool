"""Follow inherited names without assuming a positional order for parent structures."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_init_shapes import expected_sites
from tests.test_signature_order import locations, references

PROOF = "(let _ticketCode := recordId; sorry)"
VALUE = "(by exact sorry)"
TEMPLATE = """def recordId := 17
structure Seat where
  count : Nat
  allowed : True
structure Booking extends Seat where
  paid : True
  fare : Nat
def reserve (b : Booking) := b.count + b.fare
def morning : Booking where
  count := ◇
  allowed := ◆
  paid := ◆
  fare := ◇
def evening : Booking := { paid := ◆, count := ◇, fare := ◇, allowed := ◆ }
def today : Nat := reserve { count := ◇, allowed := ◆, paid := ◆, fare := ◇ }
class Vehicles where
  cars : Nat
class Ledger extends Vehicles where
  balanced : True
  buses : Nat
instance invoice : Ledger where
  cars := ◇
  balanced := ◆
  buses := ◇
structure Meter (α : Type) [Inhabited α] where
  distance : Nat
  full : True
def reading : Meter Nat := {distance := ◇, full := ◆}
structure PaidTrip extends pass : Booking where
  extra : Nat
def taxi : PaidTrip where
  allowed := ◆
  fare := ◇
  paid := ◆
  count := ◇
  extra := ◇
structure Note where
  code : Nat
  recorded : True
structure Log extends Seat, Note where
  read : True
def register : Log := {recorded := ◆, count := ◇, code := ◇, allowed := ◆, read := ◆}
"""
GUARDS = """#guard reserve morning + reserve evening == 16
#guard today == 8
#guard invoice.cars + invoice.buses == 8
#guard reading.distance == 4
#guard taxi.fare + taxi.count + taxi.extra == 12
#guard register.count + register.code == 8
"""


def examples():
    draft = TEMPLATE.replace("◇", VALUE).replace("◆", PROOF)
    filled = draft.replace(VALUE, "4")
    return draft, filled, filled.replace(PROOF, "True.intro") + GUARDS


class InheritedFields(unittest.TestCase):
    def verify(self, read):
        draft, filled, repaired = examples()
        clean = read(repaired)
        self.assertEqual(locations(clean), [])
        self.assertEqual(clean["summary"]["checks"], 6)
        proof_edit = read(filled, clean)
        self.assertEqual(proof_edit["score"], clean["score"])
        self.assertTrue(gate(proof_edit, fail_on="error")["passed"])
        pending = read(draft, proof_edit)
        self.assertEqual(len(expected_sites(draft)), 14)
        self.assertEqual(locations(pending), expected_sites(draft))
        self.assertFalse(gate(pending, fail_on="error")["passed"])
        for report in (proof_edit, pending):
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertNotIn("_ticketCode", render(report, "html"))
            self.assertFalse(any("recordId" in links for links in references(report).values()))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

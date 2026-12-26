"""A structure method's label and parameters have different lifetimes."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

FIELDS = """def ledger := 8
def cost (_ : True) (count : Nat) : Nat := count + 2
def count : Nat := 2
abbrev Fare := True → Nat → Nat
def free : Fare := fun _ n => n + 1
def fares : List Fare := [free]
def flipFare (f : Fare) (n : Nat) (h : True) := f h n
structure Booking where
  cost (count : Nat) : Fin (count + 1)
  seats : Fin (count + 1)
structure Global where
  cost (count : Nat) : Fin (_root_.cost True.intro _root_.count + 1)
structure Local where
  ticket (cost : Nat → True → Nat) : Fin (cost V P)
  other : Fin (cost P V)
structure LocalType where
  ticket (f : Fare) : Fin (f P V)
structure Advance where
  cost : Nat → True → Nat
  index : Fin (cost V P)
class SeasonPass where
  cost : Nat → True → Nat
  index : Fin (cost V P)
structure Office where
  cost (n : Nat) (h : True) : Nat
  seat : Fin (cost V P)
structure Queue where
  seat : Fin ((fares.map flipFare |>.map (fun f => f V P)).sum)
class Approval where
  seat : Fin ((fares.map flipFare |>.map (fun f => f V P)).sum)
def hold : Booking := ⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, ⟨2, by decide⟩⟩
#guard (hold.cost 7).val == 0
#guard hold.seats.val == 2
"""
PROOF = "(let _receipt := ledger; sorry)"
VALUE = "(by exact sorry)"


def cases(value, proof):
    return FIELDS.replace(" V", " " + value).replace(" P", " " + proof)


class MemberScopes(unittest.TestCase):
    def verify(self, read):
        draft = cases(VALUE, PROOF)
        report = read(draft)
        expected = [
            (i, line.index(VALUE) + VALUE.index("sorry") + 1)
            for i, line in enumerate(draft.splitlines(), 1)
            if VALUE in line
        ]
        self.assertEqual(len(expected), 8)
        self.assertEqual(locations(report), expected)
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        links = references(report)
        self.assertEqual(links["Booking"], ["count"])
        self.assertEqual(links["Global"], ["cost", "count"])
        self.assertEqual(links["Local"], ["cost"])
        self.assertEqual(links["LocalType"], ["Fare"])
        for name in ("Advance", "SeasonPass", "Office"):
            self.assertEqual(links[name], [])
        for name in ("Queue", "Approval"):
            self.assertEqual(links[name], ["fares", "flipFare"])
        self.assertFalse(any("ledger" in row for row in links.values()))
        self.assertNotIn("_receipt", render(report, "html"))

    def test_source(self):
        self.verify(source)

    def test_field_scope_preserves_the_gate(self):
        fixed = source(cases("4", "True.intro"))
        changed = source(cases("4", PROOF), fixed)
        self.assertTrue(gate(changed, fail_on="error")["passed"])
        self.assertEqual(changed["score"], fixed["score"])
        self.assertEqual(references(changed), references(fixed))
        self.assertNotIn("_receipt", render(changed, "json"))
        missing = source(cases(VALUE, "True.intro"), fixed)
        self.assertFalse(gate(missing, fail_on="error")["passed"])
        self.assertEqual(len(locations(missing)), 8)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

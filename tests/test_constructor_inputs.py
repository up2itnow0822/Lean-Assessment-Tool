"""A constructor has its own inputs, in addition to those of the enclosing type."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

SEATING = """def receipt := 12
def seats (_paid : True) (count : Nat) : Nat := count + 1

inductive Cabin where
  | assigned (slot : Fin (seats (let _badge := receipt; sorry) (by exact sorry)))
  | standby : Fin (seats (let _badge := receipt; sorry) (by exact sorry)) → Cabin
  | crew (count : True → Nat → Nat) (slot : Fin (count (let _badge := receipt; sorry) (by exact sorry)))
  | loan (seats : Nat → True → Nat) (slot : Fin (seats (by exact sorry) (let _badge := receipt; sorry)))
  | last (slot : Fin (seats (let _badge := receipt; sorry) (by exact sorry)))

inductive Train (rate : True → Nat → Nat) where
  | fare (slot : Fin (rate (let _badge := receipt; sorry) (by exact sorry)))
  | day : Fin (rate (let _badge := receipt; sorry) (by exact sorry)) → Train rate

inductive Reserved where
  | single (slot : Fin (seats (let _badge := receipt; sorry) 4))
  | empty

inductive Issued : Prop where
  | row (slot : Fin (seats (let _badge := receipt; sorry) (by exact sorry)))

structure Berth where
  slot : Fin (seats (let _badge := receipt; sorry) (by exact sorry))

structure Ticket (rate : True → Nat → Nat) where
  row : Fin (rate (let _badge := receipt; sorry) (by exact sorry))

inductive Booking : Nat → Type where
  | assigned : Booking (seats (let _badge := receipt; sorry) (by exact sorry))

structure WithSeat (n : Fin (seats (let _badge := receipt; sorry) (by exact sorry))) where
  value : Nat

inductive Capacity (n : Fin (seats (let _badge := receipt; sorry) (by exact sorry))) where
  | first : Capacity n

inductive ReservedIn (rate : True → Nat → Nat) : Nat → Type where
  | visit : ReservedIn rate (rate (let _badge := receipt; sorry) (by exact sorry))

inductive Quotes where
  | receipt : (f : True → Nat → Nat) → Fin (f (let _badge := receipt; sorry) (by exact sorry)) → Quotes

inductive Seat where
  | first (occupied : Fin (by exact sorry))
  | second : Fin (by exact sorry) → Seat
"""


class ConstructorInputs(unittest.TestCase):
    def check_reader(self, reader):
        report = reader(SEATING)
        self.assertEqual(
            locations(report),
            [
                (5, 74),
                (6, 67),
                (7, 97),
                (8, 66),
                (9, 70),
                (12, 69),
                (13, 62),
                (23, 62),
                (26, 60),
                (29, 72),
                (31, 77),
                (34, 77),
                (38, 76),
                (41, 88),
                (44, 37),
                (45, 28),
            ],
        )
        links = references(report)
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        self.assertNotIn("Issued", links)
        self.assertEqual(links["Cabin"], ["seats"])
        self.assertEqual(links["Train"], [])
        self.assertFalse(any("receipt" in group for group in links.values()))
        for fmt in ("text", "html", "json", "sarif", "markdown"):
            self.assertNotIn("_badge", render(report, fmt))

        # Replace only the missing program inputs. The approval holes remain.
        done = reader(SEATING.replace("by exact sorry", "by exact 3"))
        self.assertTrue(gate(done, fail_on="error")["passed"])
        self.assertEqual(references(done), links)
        again = reader(SEATING, baseline=done)
        self.assertFalse(gate(again, fail_on="error")["passed"])
        self.assertEqual(locations(again), locations(report))

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)

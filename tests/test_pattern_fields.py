"""A local constructor can determine the type of a method or callback in a pattern."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

BILLING = """set_option linter.unusedVariables false
abbrev Queue := List Nat
def Queue.hasStock (q : Queue) : Bool := !q.isEmpty

inductive Docket : Queue → Type where
  | ready {q : Queue} {item : Nat} : q.hasStock → Docket (item :: q)
  | first {item : Nat} : Docket [item]

def Queue.total (q : Queue) : Nat := q.sum
inductive Shipment where
  | packed (items : Queue) (ticket : Fin (items.total + 1))

structure Count where
  n : Nat
def Count.total (c : Count) := c.n
def other (s : Shipment) (q : Count) : Nat :=
  match s with
  | .packed (items := q) (ticket := t) => q.total + t.val

def units (s : Shipment) : Nat :=
  match s with
  | .packed (items := q) (ticket := t) => q.total + t.val

#guard other (.packed [4, 5] 1) ⟨20⟩ == 10
#guard Queue.hasStock [4, 5]
#guard units (.packed [4, 5] 1) == 10
"""

SCHEDULE = """set_option linter.unusedVariables false
def price (valid : True) : Nat := 10
def rate (n : Nat) : Nat := 20
def marker : Nat := 3
inductive Plan where
  | set (base : Nat) (apply : Nat → Nat)
  | agreed (apply : True → Nat) (base : Nat)
  | free

def charge : Plan → Nat
  | .set (apply := price) (base := n) => price (by exact sorry) + n
  | .agreed (base := n) (apply := rate) => rate (by let _chargeTrace := marker; exact sorry) + n
  | .free => rate (by exact sorry)
def amount (p : Plan) : Nat :=
  match p with
  | Plan.set n price => n + price (by exact sorry)
  | Plan.agreed rate n => rate (by let _chargeTrace := marker; exact sorry) + n
  | .free => price (by let _chargeTrace := marker; exact sorry)
def save (p : Plan) : Nat :=
  match p with
  | .set _ cost => cost (by exact sorry)
  | .agreed f _ => f (by let _chargeTrace := marker; exact sorry)
  | .free => marker
"""

CHECKS = """
#guard charge (.set 3 Nat.succ) == 8
#guard charge (.agreed (fun _ => 2) 3) == 5
#guard charge .free == 20
#guard amount (.set 3 Nat.succ) == 8
#guard amount (.agreed (fun _ => 2) 3) == 5
#guard amount .free == 10
#guard save (.set 3 Nat.succ) == 5
#guard save (.agreed (fun _ => 2) 3) == 2
#guard save .free == 3
"""


def repair(code):
    return code.replace("let _chargeTrace := marker; exact sorry", "trivial")


class PatternFields(unittest.TestCase):
    def compare(self, reader):
        result = reader(BILLING)
        self.assertEqual(locations(result), [])
        self.assertEqual(result["summary"]["checks"], 3)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        links = references(result)
        self.assertEqual(links["other"], ["Count", "Queue.total", "Shipment"])
        self.assertEqual(links["units"], ["Queue.total", "Shipment"])
        self.assertEqual(links["Docket"], ["Queue", "Queue.hasStock"])
        self.assertEqual(links["Shipment"], ["Queue", "Queue.total"])
        self.assertEqual(sum(map(len, links.values())), 12)

        assessment = reader(SCHEDULE)
        evidence = reader(repair(SCHEDULE))
        self.assertEqual(locations(assessment), [(11, 58), (13, 29), (16, 45), (21, 35)])
        self.assertEqual(assessment["score"], evidence["score"])
        self.assertEqual(assessment["findings"], evidence["findings"])
        self.assertEqual(assessment["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_chargeTrace", render(assessment, "json"))
        self.assertEqual(len(assessment["files"][0]["embedded_ranges"]), 4)
        links = references(assessment)
        self.assertEqual(links["charge"], ["Plan", "rate"])
        self.assertEqual(links["amount"], ["Plan", "price"])
        self.assertEqual(links["save"], ["Plan", "marker"])
        self.assertEqual(links, references(evidence))
        finished = reader(repair(SCHEDULE).replace("by exact sorry", "by exact 4") + CHECKS)
        self.assertEqual(locations(finished), [])
        self.assertEqual(references(finished), links)
        self.assertEqual(finished["summary"]["checks"], 9)

    def test_source(self):
        self.compare(lambda src: assess({"Fees.lean": src}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)

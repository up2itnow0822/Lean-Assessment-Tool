"""Keep the type of each equation argument at its own pattern position."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

PRICES = """set_option linter.unusedVariables false
structure Price where
  value : Nat
structure Count where
  units : Nat
def Price.read (p : Price) := p.value
def Count.read (c : Count) := c.units
def Count.increase (c : Count) (_ : True) (v : Nat) := c.units + v
def Price.increase (p : Price) (v : Nat) (_ : True) := p.value + v
inductive Order where
  | newly (p : Price)
  | none

def fromFirst : Price → Count → Nat
  | row, _ => row.read
def fromSecond : Price → Count → Nat
  | _, row => row.read
def fromBoth : Price → Count → Nat
  | row, unit => row.read + unit.read
def fromLater : Order → Count → Nat
  | .none, unit => unit.read
  | .newly row, _ => row.read
def mixed : Bool → Order → Count → Nat
  | true, .newly (p := row), unit => row.read + unit.read
  | _, _, unit => unit.read
def firstCost : Price → Count → Nat
  | row, _ => row.increase (by exact sorry) (by let _receiptTrace := 1; exact sorry)
def secondCost : Price → Count → Nat
  | _, row => row.increase (by let _receiptTrace := 1; exact sorry) (by exact sorry)
#guard fromFirst ⟨5⟩ ⟨3⟩ == 5
#guard fromSecond ⟨5⟩ ⟨3⟩ == 3
#guard fromBoth ⟨5⟩ ⟨3⟩ == 8
#guard fromLater .none ⟨3⟩ == 3
#guard fromLater (.newly ⟨5⟩) ⟨3⟩ == 5
#guard mixed true (.newly ⟨5⟩) ⟨3⟩ == 8
#guard mixed false (.newly ⟨5⟩) ⟨3⟩ == 3
"""

BUNDLES = """set_option linter.unusedVariables false

structure Charge where
  price : Nat
def Charge.pricePlus (c : Charge) := c.price + 1
inductive Bundle where
  | leaf (value : Charge)
  | pair (a b : Bundle)
namespace Bundle

def pricePlus (_ : Bundle) := 50
def total : Bundle → Nat
  | pair (leaf _) next => next.pricePlus
  | leaf item => item.pricePlus
  | _ => 0

def other : Bundle → Nat
  | .pair (.leaf _) next => next.pricePlus
  | .leaf item => item.pricePlus
  | _ => 0

end Bundle

#guard Bundle.total (.leaf ⟨2⟩) == 3
#guard Bundle.total (.pair (.leaf ⟨1⟩) (.leaf ⟨2⟩)) == 50
#guard Bundle.other (.leaf ⟨2⟩) == 3
#guard Bundle.other (.pair (.leaf ⟨1⟩) (.leaf ⟨2⟩)) == 50
"""


ROUTES = """set_option linter.unusedVariables false
inductive Route (α : Type) where
  | stop : Route α
  | visit : α → Route α → Route α

def Route.fare (_ : Route α) := 6
def cost : Route Nat → Nat
  | .stop => 0
  | .visit _ rest => rest.fare

inductive Quote where
  | fee : (Nat → Nat) → Quote
  | free : (True → Nat) → Quote

def amount : Quote → Nat
  | .fee compute => compute (by exact sorry)
  | .free compute => compute (by let _receiptTrace := 2; exact sorry)

#guard cost (.visit 3 .stop) == 6
#guard cost .stop == 0
"""


ALTERNATIVES = """set_option linter.unusedVariables false
def extra : Nat := 3
def bill (_ : True) := 3
def recordFee (n : Nat) := n
inductive Plan where
  | free
  | paid (run : Nat → Nat)
  | checked (valid : True → Nat)
def charge : Plan → Nat
  | .free => by
      have _stable : True := by let _receiptTrace := extra; trivial
      exact 0
  | .paid bill => bill (by exact sorry)
  | .checked recordFee => recordFee (by let _receiptTrace := extra; exact sorry)
def checked (plan : Plan) : Nat :=
  match plan with
  | .free =>
    have _stable : True := by let _receiptTrace := extra; trivial
    0
  | .paid (run := bill) => bill (by exact sorry)
  | .checked (valid := recordFee) => recordFee (by let _receiptTrace := extra; exact sorry)
"""


class EquationInputs(unittest.TestCase):
    def compare(self, reader):
        report = reader(PRICES)
        links = references(report)
        self.assertEqual(sum(map(len, links.values())), 29)
        self.assertEqual(links["fromFirst"], ["Count", "Price", "Price.read"])
        self.assertEqual(links["fromSecond"], ["Count", "Count.read", "Price"])
        self.assertEqual(links["fromBoth"], ["Count", "Count.read", "Price", "Price.read"])
        for caller in ("fromLater", "mixed"):
            self.assertEqual(links[caller], ["Count", "Count.read", "Order", "Price.read"])
        self.assertEqual(links["firstCost"], ["Count", "Price", "Price.increase"])
        self.assertEqual(links["secondCost"], ["Count", "Count.increase", "Price"])
        self.assertEqual(locations(report), [(27, 38), (29, 79)])
        self.assertEqual(report["summary"]["checks"], 7)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_receiptTrace", render(report, "json"))

        result = reader(BUNDLES)
        links = references(result)
        self.assertEqual(sum(map(len, links.values())), 9)
        for caller in ("Bundle.total", "Bundle.other"):
            self.assertEqual(links[caller], ["Bundle", "Bundle.pricePlus", "Charge.pricePlus"])
        self.assertEqual(locations(result), [])
        self.assertEqual(result["summary"]["checks"], 4)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)

        routes = reader(ROUTES)
        self.assertEqual(locations(routes), [(16, 39)])
        self.assertEqual(routes["summary"]["checks"], 2)
        self.assertEqual(routes["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_receiptTrace", render(routes, "json"))
        self.assertEqual(references(routes)["cost"], ["Route", "Route.fare"])
        self.assertEqual(references(routes)["amount"], ["Quote"])

    def later_arms(self, reader):
        before = reader(
            ALTERNATIVES.replace("by let _receiptTrace := extra; trivial", "True.intro")
        )
        after = reader(ALTERNATIVES)
        self.assertEqual(before["findings"], after["findings"])
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(references(before), references(after))
        self.assertEqual(locations(after), [(13, 34), (20, 43)])
        self.assertEqual(after["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_receiptTrace", render(after, "json"))
        for name in ("charge", "checked"):
            self.assertEqual(references(after)[name], ["Plan"])

    def test_source(self):
        def scan(code):
            return assess({"Checkout.lean": code})

        self.compare(scan)
        self.later_arms(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)
        self.later_arms(evaluate)

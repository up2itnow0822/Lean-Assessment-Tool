"""A constructor parameter or match pattern can share an outer name."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate
from .test_signature_order import locations, references

ENTRIES = """set_option linter.unusedVariables false

def amount : Nat := 10
def fee : Nat := 2
def tax : Nat := 1
def valid : Nat := 3
def today : Nat := 5
abbrev TicketNo := Nat

inductive Entry where
  | free
  | paid (amount : Nat) (fee : Fin (amount + 1))
  | issued (TicketNo : TicketNo) (valid : TicketNo < 10)
  | billed (today : Nat) (tax : Fin (today + 1))

inductive Receipt where
  | first (tax : Nat) (rate : Fin (tax + 1))
  | later (today : Fin (tax + 1))

def cost : Entry → Nat
  | .free => 0
  | .paid (amount := today) (fee := tax) => today + tax.val
  | .issued (TicketNo := today) _ => today
  | .billed today tax => today + tax.val

def dayRate (entry : Entry) : Nat :=
  match entry with
  | .paid (amount := today) (fee := tax) => today + tax.val
  | .free => today + tax
  | _ => 0

def discount (amount : Nat) (tax : Nat) := amount - tax
def charge := discount (tax := tax) (amount := amount)
def base : Entry → Nat
  | .paid (fee := _) (amount := today) => discount (amount := today) (tax := tax)
  | _ => today

#guard cost (.paid 2 1) == 3
#guard cost (.issued 1 (by decide)) == 1
#guard dayRate .free == 6
#guard dayRate (.paid 4 3) == 7
#guard charge == 9
#guard base .free == 5
#guard base (.paid 5 2) == 4
"""

TICKETS = """set_option linter.unusedVariables false
def a : Nat := 7
def b : Nat := 8
def f : Nat := 9
def as : Nat := 1
def bs : Nat := 2
def head : Nat := 3
def tail : Nat := 4

inductive Tickets where
  | empty
  | add (head : Nat) (tail : Tickets)

def combine : Tickets → Tickets → (Nat → Nat → Nat) → Nat
  | .add (tail := as) (head := a), .add b bs, f => f a b
  | _, _, _ => 0
def nested : Tickets → Nat
  | .add (head := a) (tail := .add (head := b) (tail := as)) => a + b
  | _ => 0
def later : Tickets → Nat
  | .add (head := a) (tail := .add (head := b) (tail := as)) => a + b
  | .add a _ => a
  | .empty => a + b + as
def expr : Tickets → Nat
  | .empty => f
  | .add (head := f) (tail := _) => f

#guard combine (.add 4 .empty) (.add 5 .empty) Nat.add == 9
#guard later (.add 4 (.add 5 .empty)) == 9
#guard nested (.add 4 (.add 5 .empty)) == 9
#guard later .empty == 16
#guard expr (.add 1 .empty) == 1
#guard expr .empty == 9
"""


class PatternNames(unittest.TestCase):
    def check_cases(self, reader):
        entries = reader(ENTRIES)
        self.assertEqual(locations(entries), [])
        self.assertEqual(entries["summary"]["checks"], 7)
        links = references(entries)
        self.assertEqual(sum(map(len, links.values())), 13)
        self.assertEqual(links["Entry"], ["TicketNo"])
        self.assertEqual(links["Receipt"], ["tax"])
        self.assertEqual(links["cost"], ["Entry"])
        self.assertEqual(links["dayRate"], ["Entry", "tax", "today"])
        self.assertEqual(links["charge"], ["amount", "discount", "tax"])
        self.assertEqual(links["base"], ["Entry", "discount", "tax", "today"])

        tickets = reader(TICKETS)
        self.assertEqual(locations(tickets), [])
        self.assertEqual(tickets["summary"]["checks"], 6)
        links = references(tickets)
        self.assertEqual(sum(map(len, links.values())), 8)
        self.assertEqual(links["Tickets"], [])
        self.assertEqual(links["combine"], ["Tickets"])
        self.assertEqual(links["nested"], ["Tickets"])
        self.assertEqual(links["later"], ["Tickets", "a", "as", "b"])
        self.assertEqual(links["expr"], ["Tickets", "f"])

    def test_source(self):
        self.check_cases(lambda text: assess({"Entries.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_cases(evaluate)

    def test_legacy_lambda_body_keeps_real_links(self):
        src = """def tax := 4
def lhs := 1
def val := 2
def body := 7
def paid := λ lhs val body, (lhs val) + (tax + body)
"""
        self.assertEqual(references(assess({"Legacy.lean": src}))["paid"], ["tax"])

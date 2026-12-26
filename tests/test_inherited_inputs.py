"""Resolve local member types before globals and retain explicit root references."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references


def ticket(*, missing, pending):
    data = "(by exact sorry)" if missing else "4"
    approval = "(let _privateEntry := note; sorry)"
    evidence = approval if pending else "True.intro"
    bound = "by exact sorry" if missing else "by decide"
    local = approval if pending else "evidence"
    return f"""def Amount := True
def Allowed := Nat
def note := 8
def tariff (_ : True) (km : Nat) := km
structure Signature where
  Amount : Type
  Allowed : Prop
  tariff : Nat → True → Nat
structure Price extends Signature where
  tag : Nat
structure Ticket extends Price where
  fare : Amount
  paid : Allowed
  seat : Fin (tariff {data} {evidence})
def ride : Ticket := {{ Amount := Nat, Allowed := True, tariff := fun n _ => n + 1, tag := 6,
                       fare := {data}, paid := {evidence}, seat := ⟨0, {bound}⟩ }}
structure Manual extends Signature where
  fee : _root_.Allowed
  valid : _root_.Amount
  seat : Fin (_root_.tariff True.intro 4)
def readSeat (p : Prop) (evidence : p) : {{h : p // True}} := ⟨{local}, True.intro⟩
def publish (_ : {{h : True // True}}) := 3
def route : Nat := publish ⟨{evidence}, True.intro⟩
"""


CHECKS = """#guard Nat.beq ride.fare 4
#guard ride.seat.val == 0
#guard route == 3
"""


class InheritedInputs(unittest.TestCase):
    def check_bindings(self, read):
        checked = read(ticket(missing=False, pending=False) + CHECKS)
        self.assertEqual(locations(checked), [])
        self.assertEqual(checked["summary"]["checks"], 3)
        pending = read(ticket(missing=False, pending=True), baseline=checked)
        draft = read(ticket(missing=True, pending=True), baseline=pending)
        self.assertEqual(locations(draft), [(14, 32), (16, 42)])
        self.assertFalse(gate(draft, fail_on="error")["passed"])
        self.assertEqual(locations(pending), [])
        self.assertTrue(gate(pending, fail_on="error")["passed"])
        for r in (checked, pending, draft):
            links = references(r)
            self.assertEqual(links["Price"], ["Signature"])
            self.assertEqual(links["Ticket"], ["Price"])
            self.assertEqual(links["Manual"], ["Allowed", "Amount", "Signature", "tariff"])
            self.assertEqual(links["ride"], ["Ticket"])
            self.assertFalse(any("note" in row for row in links.values()))
            self.assertEqual(r["summary"]["uncertain_regions"], 0)
            for fmt in ("json", "text", "sarif", "markdown", "html"):
                self.assertNotIn("_privateEntry", render(r, fmt))

    def test_source(self):
        self.check_bindings(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_bindings(evaluate)

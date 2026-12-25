"""Type-level bindings can change which arguments are proofs."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

FIELDS = """set_option linter.unusedVariables false

structure Compare where
  run :
    let := 0; let := 2
    ∀ a b : Nat, a = b → Nat
  named :
    let Price := Nat
    ∀ a b : Price, a = b → Nat
  check :
    let Paid := True
    ∀ a : Nat, Paid → Nat → Nat

def total (r : Compare) := r.run (by exact sorry) (by exact sorry) (by let _receipt := 9; exact sorry)
def named (r : Compare) := r.named (by exact sorry) (by exact sorry) (by let _receipt := 8; exact sorry)
def charge (r : Compare) := r.check (by exact sorry) (by let _receipt := 7; exact sorry) (by exact sorry)
def repair : Compare := ⟨fun a b _ => a+b, fun a b _ => a+b, fun n _ k => n+k⟩
#guard repair.run 2 2 rfl == 4
#guard repair.named 3 3 rfl == 6
#guard repair.check 4 True.intro 7 == 11
"""
MIXED = """structure Fees where
  amount : Nat → let Coupon := True; ∀ n : Nat, Coupon → Nat
  total (n : Nat) : let Valid := True; Valid → Nat → Nat
  eligible : let Valid := True; Nat → let Standing := Valid; Standing → Nat
def invoice (f : Fees) :=
  f.amount (by exact sorry) (by exact sorry) (by let _proofMarker := 7; exact sorry)
def bill (f : Fees) :=
  f.total (by exact sorry) (by let _proofMarker := 8; exact sorry) (by exact sorry)
def check (f : Fees) :=
  f.eligible (by exact sorry) (by let _proofMarker := 9; exact sorry)
def compose : Fees := ⟨fun n k _ => n+k, fun n _ k => n+k, fun n _ => n⟩
#guard compose.total 3 True.intro 4 == 7
"""
CALLS = """set_option linter.unusedVariables false
abbrev TokenType := Nat
abbrev Units := True
def owner (process : let Units := Nat; ∀ m : Units, True → Nat) :=
  process (by exact sorry) (by let _receipt := 1; exact sorry)
def fromToken (process : let TokenType := True; ∀ n : Nat, TokenType → Nat → Nat) :=
  process (by exact sorry) (by let _receipt := 2; exact sorry) (by exact sorry)
section
variable (bill : let TokenType := True; ∀ n : Nat, TokenType → Nat → Nat)
def sectionBill := bill (by exact sorry) (by let _receipt := 3; exact sorry) (by exact sorry)
end
def feeFor : let TokenType := True; ∀ n : Nat, TokenType → Nat → Nat := fun a _ b => a + b
def total := feeFor (by exact sorry) (by let _receipt := 4; exact sorry) (by exact sorry)
def trailing :=
  let val : let TokenType := True; ∀ n : Nat, TokenType → Nat → Nat := fun a _ b => a + b
  val (by exact sorry) (by let _receipt := 5; exact sorry) (by exact sorry)
#guard feeFor 5 True.intro 2 == 7

def convert (a : Nat) : Nat :=
  let val : let TokenType := True; TokenType → Nat → Nat := fun _ k => k
  val True.intro (a : TokenType)
#guard convert 7 == 7
"""

SIGNED = """def charge (total : Nat) :=
  let invoice (n : Nat) : let Paid := True; ∀ a : Nat, Paid → Nat → Nat :=
    fun a _ b => n + a + b
  invoice total (by exact sorry) (by let _proofMarker := 2; exact sorry) (by exact sorry)
def amount :=
  let invoice (n : Nat) : let Paid := True; ∀ a : Nat, Paid → Nat → Nat :=
    fun a _ b => n + a + b
  invoice 5 7 True.intro 1
#guard amount == 13
"""

FIELD_HOLES = [(14, 44), (14, 61), (15, 46), (15, 63), (16, 47), (16, 100)]
MIXED_HOLES = [(6, 22), (6, 39), (8, 21), (8, 78), (10, 24)]
CALL_HOLES = [(5, 21), (7, 21), (7, 74), (10, 35), (10, 88), (13, 31), (13, 84), (16, 17), (16, 70)]


class TypeLevelInputs(unittest.TestCase):
    def check_programs(self, reader):
        for source, expected, checks, proofs in (
            (FIELDS, FIELD_HOLES, 3, 6),
            (MIXED, MIXED_HOLES, 1, 4),
            (CALLS, CALL_HOLES, 2, 7),
            (SIGNED, [(4, 27), (4, 84)], 1, 2),
        ):
            with self.subTest(first=expected[0]):
                report = reader(source)
                self.assertEqual(locations(report), expected)
                self.assertEqual(report["summary"]["checks"], checks)
                self.assertEqual(report["summary"]["embedded_excluded"], proofs)
                self.assertEqual(report["summary"]["uncertain_regions"], 0)
                for kind in ("json", "html", "markdown", "sarif", "text"):
                    output = render(report, kind)
                    self.assertNotIn("_proofMarker", output)
                    self.assertNotIn("_receipt", output)
                if source == CALLS:
                    links = references(report)
                    self.assertEqual(links["trailing"], [])
                    self.assertEqual(links["convert"], ["TokenType"])
                    self.assertEqual(links["total"], ["feeFor"])

    def test_source(self):
        self.check_programs(lambda text: assess({"Invoice.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_programs(evaluate)

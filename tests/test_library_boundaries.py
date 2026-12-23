"""Pair original programs with patterns found in Lean's own source."""

import json
import shutil
import subprocess
import unittest

from lean_assess.engine import assess
from tests.test_cli import cli
from tests.test_import_visibility import errors

SECTIONS = """inductive Mode where
  | «local» | «scoped» | «meta» | «noncomputable» | «unsafe»
def first : Mode := .local
def firstFee : Nat := sorry
def second : Mode := .scoped
def secondFee : Nat := sorry
def third : Mode := .meta
def thirdFee : Nat := sorry
def fourth : Mode := .noncomputable
def fourthFee : Nat := sorry
def fifth : Mode := .unsafe
def fifthFee : Nat := sorry
class abbrev Ready (m : Type → Type) := Monad m
"""

OPENED = """namespace Freight
namespace Region
def Approved : Prop := True
abbrev Cost := Nat
end Region
open Region
def allowed : Approved := sorry
def rate : Cost := sorry
end Freight
open Freight Region
def authorized : Approved := sorry
def price : Cost := sorry
namespace Nearby
namespace Region
abbrev Approved := Nat
end Region
def localPrice : Region.Approved := sorry
end Nearby
"""

SYMBOLS = """import Std
open scoped Lean.Order
variable {L : Type} [Lean.Order.PartialOrder L]
def priority (x : L) : x ⊑ x := sorry
open scoped Std.Do
def fromStatus (P : Std.Do.SPred []) : P ⊣⊢ₛ P := sorry
def actual : Nat := sorry
"""

RELATIVE = """namespace Bank
namespace Entry
theorem approved : True := trivial
abbrev Rate := Nat
def qty := 1
end Entry
def approved := 1
def Entry.typed := @approved
def Entry.unsigned := @qty
#check (show True from Entry.typed)
#check (show Nat from Entry.unsigned)
end Bank
inductive Valid : Nat → Prop
  | zero : Valid 0
abbrev Valid.initial := @Valid.zero
inductive Stamp : Type
  | initial
def start := @Stamp.initial
"""

QUALIFIED = """namespace Bank
namespace Entry
abbrev Price := Nat
def Approved : Prop := True
end Entry
def Price : Prop := True
abbrev Approved := Nat
def Entry.fee : Price := sorry
def Entry.allow : Approved := sorry
def Entry.run : Nat := let fee : Price := sorry; fee + 1
def Entry.withDefault (fee : Price := sorry) : Nat := fee + 1
#check (show Nat from Entry.fee)
#check (show Entry.Approved from Entry.allow)
end Bank
"""

SAMPLES = [
    (SECTIONS, ["firstFee", "secondFee", "thirdFee", "fourthFee", "fifthFee"], 0),
    (OPENED, ["Freight.rate", "price", "Nearby.localPrice"], 2),
    (SYMBOLS, ["actual"], 2),
    (RELATIVE, [], 4),
    (QUALIFIED, ["Bank.Entry.fee", "Bank.Entry.run", "Bank.Entry.withDefault"], 1),
]


class BoundaryTests(unittest.TestCase):
    def test_named_aliases_modifiers_and_relative_opens(self):
        for text, failures, excluded in SAMPLES:
            with self.subTest(source=text):
                result = assess({"Main.lean": text})
                self.assertEqual(errors(result), [("COR001", decl) for decl in failures])
                self.assertEqual(result["summary"]["proofs_excluded"], excluded)
        self.assertEqual(
            assess({"M.lean": SECTIONS})["files"][0]["declarations"][-1]["name"], "Ready"
        )

    def test_relative_opens_respect_import_scope_and_nearer_names(self):
        source = "namespace Coastal.Route\ndef Live : Prop := True\nend Coastal.Route"
        client = """import Schedule
namespace Coastal
open Route in
def yes : Live := sorry
end Coastal
namespace Day
namespace Route
abbrev Live := Nat
end Route
open Route
def days : Live := sorry
end Day
"""
        r = assess({"Schedule.lean": source, "Client.lean": client})
        self.assertEqual(errors(r), [("COR001", "Day.days")])
        self.assertEqual(r["summary"]["proofs_excluded"], 1)

    def test_captured_parentheses_do_not_consume_the_next_declaration(self):
        source = """def leftToken := fun
  | `(piece| (%$atom $x) => atom
  | _ => fallback
def transit : Nat := sorry
def rightToken := fun
  | `(piece| $x )%$atom ) => atom
  | _ => fallback
def amount : Nat := sorry
"""
        r = assess({"Parser.lean": source})
        self.assertEqual(errors(r), [("COR001", "transit"), ("COR001", "amount")])
        self.assertEqual(r["summary"]["units"], 4)

    def test_identical_punctuation_outside_its_namespace_can_be_data(self):
        source = """def slot (x y : Nat) : Type := Fin (x + y + 1)
infix:50 " ⊑ " => slot
def fee : 1 ⊑ 2 := sorry
"""
        self.assertEqual(errors(assess({"Other.lean": source})), [("COR001", "fee")])

    @unittest.skipUnless(shutil.which("lean"), "Lean required for independent reference")
    def test_compiler_matches_the_original_programs(self):
        for code, failures, excluded in SAMPLES:
            with self.subTest(source=code):
                checked = subprocess.run(
                    ["lean", "--stdin"], input=code, capture_output=True, text=True, timeout=60
                )
                self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
                run = cli("-", "--trusted-lean", "-f", "json", text=code)
                self.assertEqual(run.returncode, 0, run.stderr)
                result = json.loads(run.stdout)
                self.assertEqual(errors(result), [("COR001", decl) for decl in failures])
                self.assertEqual(result["summary"]["proofs_excluded"], excluded)

"""A type-local name has a lexical scope even if the same name exists outside."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

BILL = """abbrev Price := Nat
abbrev Paid := Nat
def invoice (base : Price) : let Paid := True; let Count := Nat; Paid → Count → Nat :=
  fun _ count => base + count
#guard invoice 3 True.intro 7 == 10
"""
METRIC = """abbrev Amount := Int
abbrev Rate := Nat

structure Fare where
  price : let Amount := Nat; let Paid := True; Amount → Paid → Nat

structure FareGroup where
  maxSize : Nat

structure Fee where
  price : let Paid := True; Rate → Paid → Nat

def flat : Fare := ⟨fun n _ => n⟩
def miles : Amount := 3
def fixed : Fee := ⟨fun n _ => n⟩
#guard flat.price 4 True.intro == 4
#guard fixed.price 5 True.intro == 5
"""
FIELDS = """abbrev Amount := Int
abbrev Tax := True
abbrev Rate := Nat
abbrev Mode := Bool

def typed (base : Rate) : let Amount := Nat; let Mode := True; Amount → Mode → Nat :=
  fun a _ => base + a

def returned (base : Rate) (f : let Amount := Nat; let Mode := True; Amount → Mode → Nat) :=
  f base True.intro

def shadow (base : Rate) :=
  let charge : let Amount := Nat; let Mode := True; Amount → Mode → Nat := fun n _ => n + base
  charge 1 True.intro

def later (base : Rate) : Amount :=
  let charge : let Amount := Nat; let Mode := True; Amount → Mode → Nat := fun n _ => n + base
  let last : Amount := 3
  last + Int.ofNat (charge 1 True.intro)

def before : let Amount := Amount; let Mode := True; Amount → Mode → Int :=
  fun n _ => n

def recursiveAlias : let Amount := Nat; let Mode := Amount; Amount → Mode → Nat :=
  fun a b => a + b

def quantified : let Amount := Nat; ∀ n : Amount, let Tax := n = 4; Tax → Amount :=
  fun n _ => n

def between (f : let Amount := Nat; let Mode := True; Amount → Mode → Nat)
    (n : Amount) : Int := n + Int.ofNat (f 3 True.intro)

structure Tag where
  price : let Amount := Nat; let Mode := True; Amount → Mode → Nat
  next : Amount

structure Same where
  price : let Amount := Nat; let Mode := True; Amount → Mode → Nat
  next : Rate

structure Twice where
  price : let Amount := Nat; let Mode := True; Amount → Mode → Nat
  flag : Mode
  tax : Tax

structure Default where
  price : let Amount := Nat; let Mode := True; Amount → Mode → Nat
  next : Amount := 3

def stacked :
    let Amount := Nat
    let Mode := True
    Amount → Mode → Nat :=
  fun n _ => n

#guard typed 2 4 True.intro == 6
#guard returned 3 (typed 2) == 5
#guard shadow 6 == 7
#guard later 5 == 9
#guard before 2 True.intro == 2
#guard recursiveAlias 4 5 == 9
#guard quantified 4 rfl == 4
#guard between (typed 7) 6 == 16
#guard stacked 8 True.intro == 8
"""
SECTION = """section
variable (Paid : Nat)
def invoice (base : Nat) : let Paid := True; let Count := Nat; Paid → Count → Nat :=
  fun _ count => base + count
def subtotal := invoice 3 (by let _voucherMark := 7; exact sorry) (by exact sorry)
#guard invoice 3 True.intro 7 == 10
end
"""


EXPENSES = """abbrev Paid := Nat
def sorting : Nat := 1
def packing : Nat := 2
def fuel : Nat := 3
def handling : Nat := 4
def waiting : Nat := 5
def delivery : Nat := 6
def carrier : Nat := 7
def deposit : Nat := 8
def storage : Nat := 9
def insurance : Nat := 10
def total : let Paid := True; Nat → let Approval := Paid; Approval → Nat :=
  fun n _ => n + sorting + packing + fuel + handling + waiting
    + delivery + carrier + deposit + storage + insurance
#guard total 10 True.intro == 65
"""


def scan(text, policy=None):
    return assess({"Invoice.lean": text}, policy=policy)


def used(report):
    return {name: targets for name, targets in references(report).items() if targets}


class TypeAliasLinks(unittest.TestCase):
    def check_rename(self, reader):
        renamed = BILL.replace("let Paid", "let Allowed").replace("; Paid →", "; Allowed →")
        for text in (BILL, renamed):
            result = reader(text, policy=Policy(dependencies=1))
            self.assertEqual(used(result), {"invoice": ["Price"]})
            self.assertTrue(gate(result, thresholds={"cohesion": 100})["passed"])
            self.assertEqual(result["summary"]["checks"], 1)
        renamed = METRIC.replace("let Amount", "let Budget").replace("; Amount →", "; Budget →")
        for text in (METRIC, renamed):
            result = reader(text)
            self.assertEqual(
                used(result),
                {"Fee": ["Rate"], "flat": ["Fare"], "miles": ["Amount"], "fixed": ["Fee"]},
            )
            self.assertIn("COH002", [f["rule"] for f in result["findings"]])
            self.assertEqual(result["score"]["dimensions"]["cohesion"], 99)
            self.assertFalse(gate(result, thresholds={"cohesion": 100})["passed"])

    def check_limit(self, reader):
        renamed = EXPENSES.replace("let Paid", "let Accepted").replace(":= Paid;", ":= Accepted;")
        extra = (
            EXPENSES.replace("def total", "def toll : Nat := 1\ndef total")
            .replace("storage + insurance", "storage + insurance + toll")
            .replace("== 65", "== 66")
        )
        for text, count in ((EXPENSES, 10), (renamed, 10), (extra, 11)):
            result = reader(text)
            links = used(result)["total"]
            self.assertNotIn("Paid", links)
            self.assertEqual(len(links), count)
            self.assertEqual(result["summary"]["checks"], 1)
            self.assertEqual(locations(result), [])
            warnings = [f["rule"] for f in result["findings"] if f["rule"] == "COH003"]
            self.assertEqual(warnings, ["COH003"] if count == 11 else [])
            self.assertEqual(gate(result, thresholds={"cohesion": 100})["passed"], count == 10)

    def check_fields(self, reader):
        result = reader(FIELDS)
        self.assertEqual(locations(result), [])
        self.assertEqual(result["summary"]["checks"], 9)
        self.assertEqual(
            used(result),
            {
                "typed": ["Rate"],
                "shadow": ["Rate"],
                "returned": ["Rate"],
                "later": ["Amount", "Rate"],
                "before": ["Amount"],
                "between": ["Amount"],
                "Tag": ["Amount"],
                "Same": ["Rate"],
                "Twice": ["Mode", "Tax"],
                "Default": ["Amount"],
            },
        )

    def check_section(self, reader):
        for text in (SECTION, SECTION.replace("(by exact sorry)", "7")):
            expected = [(5, 77)] if text == SECTION else []
            result = reader(text)
            self.assertEqual(locations(result), expected)
            self.assertEqual(used(result), {"subtotal": ["invoice"]})
            self.assertEqual(result["summary"]["checks"], 1)
            self.assertEqual(result["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(result, fail_on="error")["passed"], not expected)
            self.assertNotIn("_voucherMark", json.dumps(result))

    def test_source(self):
        self.check_rename(scan)
        self.check_limit(scan)
        self.check_fields(scan)
        self.check_section(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_rename(evaluate)
        self.check_limit(evaluate)
        self.check_fields(evaluate)
        self.check_section(evaluate)

"""Unification hints and generalized section parameters keep their lexical owners."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

HINTS = """structure Meter where
  units : Nat
def Meter.fee (r : Meter) (_paid : True) (_quantity : Nat) := r.units
def row := 8
def roll := 17
unif_hint ticket (row : Meter) where
  |-
  row.fee (by let _proofBudget := 3; exact sorry) (by exact sorry) =?= row.units
#guard row == 8

local unif_hint (roll : Meter) where
  ⊢ roll.fee (by exact sorry) (by exact sorry) ≟ roll.units
#guard roll == 17
"""

GENERALIZED = """set_option linter.unusedVariables false
class Chargeable (α : Sort u) where
  fee : α → Nat

section
variable [Chargeable α]
def before (arg : α) := arg
namespace Credits
abbrev α := True
def applyReduction (k : α → Nat) := k (by let _receiptNote := 3; exact sorry)
#guard applyReduction (fun _ => 8) == 8
end Credits
def after (arg : α) := arg
namespace Invoices
abbrev α := Nat
def applyPrice (k : α → Nat) := k (by exact sorry)
end Invoices
end

abbrev Quantity := True
section
variable (Quantity : Type)
def charge (take : Quantity → Nat) := take (by exact sorry)
end
def noCharge (take : Quantity → Nat) := take (by exact sorry)
#guard noCharge (fun _ => 13) == 13
"""

NAMED = """namespace Sales
unif_hint closing (x : Nat) where
  ⊢ (x + 0) =?= x

def certified (n : Nat) : closing n := by
  let _proofBudget := 4
  exact sorry

def apply (n : Nat) (_ok : closing n) (_fee : Nat) := n

def total (n : Nat) := apply n (by exact sorry) (by exact sorry)

def gate (n : Nat) := closing n

example : closing 3 := rfl
#guard (4 + 0) == 4
end Sales
"""

HEADER = """module
namespace Prices
unif_hint identityFee (charge : Nat) where
  ⊢ charge + 0 ≟ charge
scoped unif_hint identityRate (rate : Nat) where
  ⊢ rate * 0 ≟ 0
local unif_hint privateBudget (n : Nat) where
  ⊢ n + 0 ≟ n
end Prices
"""

CONSUMER = """import Prices

def balanceOk (n : Nat) : Prices.identityFee n := by
  let _voucherNote := 4
  exact sorry

def approved (n : Nat) : Prices.identityRate n := by exact sorry

def ordinary (n : Nat) (_h : Prices.identityFee n) (fee : Nat) := n + fee
def amount (n : Nat) := ordinary n (by exact sorry) (by exact sorry)
#guard ordinary 4 rfl 9 == 13
"""

RANKED = """class Ranked (α : Type) where
  rank : α → Nat
variable [Ranked α]
axiom α : Type
axiom entry : α
axiom next : α
noncomputable def readItem := entry
"""


def scan(text):
    return assess({"Charges.lean": text})


class HintScope(unittest.TestCase):
    def check_hints(self, reader):
        report = reader(HINTS)
        self.assertEqual(locations(report), [(8, 61), (12, 41)])
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["embedded_excluded"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        hints = [u for u in report["files"][0]["declarations"] if u["kind"] == "unif_hint"]
        self.assertEqual([u["line"] for u in hints], [6, 11])
        self.assertEqual([u["name"] for u in hints], ["ticket", "<unif_hint>"])
        for u in hints:
            self.assertEqual(u["references"], ["Meter", "Meter.fee"])
        for kind in ("json", "html", "text", "markdown", "sarif"):
            self.assertNotIn("_proofBudget", render(report, kind))

    def check_sections(self, reader):
        ranked = reader(RANKED)
        self.assertEqual(locations(ranked), [])
        for name in ("entry", "next"):
            self.assertEqual(references(ranked)[name], ["α"])
        report = reader(GENERALIZED)
        self.assertEqual(locations(report), [(16, 45), (23, 54)])
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["embedded_excluded"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        graph = references(report)
        self.assertEqual(graph["Credits.applyReduction"], ["Credits.α"])
        self.assertEqual(graph["Invoices.applyPrice"], ["Invoices.α"])
        self.assertEqual(graph["noCharge"], ["Quantity"])
        for name in ("before", "after", "charge"):
            self.assertEqual(graph[name], [])
        self.assertNotIn("_receiptNote", render(report, "json"))

    def check_named(self, reader, prefix=""):
        report = reader(NAMED.replace("unif_hint", prefix + "unif_hint"))
        self.assertEqual(locations(report), [(11, 59)])
        self.assertEqual(report["files"][0]["proof_ranges"], [[5, 7], [15, 15]])
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(
            references(report),
            {
                "Sales.closing": [],
                "Sales.apply": ["Sales.closing"],
                "Sales.total": ["Sales.apply"],
                "Sales.gate": ["Sales.closing"],
            },
        )
        hint = report["files"][0]["declarations"][0]
        self.assertEqual(hint["parameters"], 1)
        self.assertEqual(hint["public"], prefix != "local ")
        for kind in ("json", "html", "text", "markdown", "sarif"):
            self.assertNotIn("_proofBudget", render(report, kind))

    def test_named_hint_in_a_module(self):
        report = assess({"Prices.lean": HEADER, "Consumer.lean": CONSUMER})
        self.assertEqual(locations(report), [(10, 63)])
        self.assertEqual(report["summary"]["proofs_excluded"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        files = {f["path"]: f for f in report["files"]}
        self.assertEqual(
            {d["name"]: d["public"] for d in files["Prices.lean"]["declarations"]},
            {
                "Prices.identityFee": True,
                "Prices.identityRate": True,
                "Prices.privateBudget": False,
            },
        )
        for kind in ("json", "html", "text", "markdown", "sarif"):
            self.assertNotIn("_voucherNote", render(report, kind))

    def test_source(self):
        self.check_hints(scan)
        self.check_sections(scan)
        for prefix in ("", "local ", "scoped "):
            self.check_named(scan, prefix)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_hints(evaluate)
        self.check_sections(evaluate)
        self.check_named(evaluate)

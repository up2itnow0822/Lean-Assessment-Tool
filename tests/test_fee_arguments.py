"""A discount proof and a pending fee occupy different slots of a saved call."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

STAMP = "(by let _signedNote := auditValue; exact sorry)"
FEE = "(by exact sorry)"
PRICING = """set_option linter.unusedVariables false
def auditValue := 91
def price (promo : Bool) (base : Nat) (rate : Nat := base)
    (ok : (if promo then id (a := 7) else rate) = 7)
    (valid : True) (fee : Nat) : Nat := base + rate + fee
def total (promo : Bool) : Nat :=
  let finish := price promo (ok := (by simp [id] : (if promo then id (a := 7) else 7) = 7))
"""
EXAMPLES = [
    "(if False then id 7 else k) = 7",
    "(if False then id (a := 7) else k) = 7",
    "(if False then _root_.id (a := 7) else k) = 7",
    "(if False then @id _ 7 else k) = 7",
    "(if False then saved (item := 7) else k) = 7",
    "(if False then 6 + 1 else k) = 7",
    "(if False then max 6 7 else k) = 7",
    "(if False then ((fun x => x) 7) else k) = 7",
    "(let f := @id; (if False then f (a := 7) else k) = 7)",
    "(let f x := x; (if False then f 7 else k) = 7)",
    "(let checked := fun v => v = 7; checked (v := k))",
    "(let checked v := v = 7; checked (v := k))",
    "(let checked := fun v => v = 7; let f := checked; f (v := k))",
    "(fun x y => id x = y) (y := k) (x := 7)",
    "(fun x y => x = id y) (x := k) 7",
]
FIXED = [
    "(if False then id (α := Nat) (a := 7) else k) = 7",
    "(if False then @id Nat 7 else k) = 7",
    "(if False then (7 : Nat) else k) = 7",
    "(if False then ((fun (x : Nat) => x) 7) else k) = 7",
    "(if False then (let value : Nat := 7; value) else k) = 7",
]


def prices():
    lines = [
        "set_option linter.unusedVariables false",
        "def auditValue := 91",
        "def passOn {α : Sort u} (item : α) := item",
        "def saved := @passOn",
    ]
    sites = []
    for i, form in enumerate(EXAMPLES + FIXED):
        instance = form.replace(" k)", " 7)").replace(" k ", " 7 ")
        lines.extend(
            [
                f"def entry{i} (base : Nat) (k : Nat := base) (fixed : {form}) (ok : True) (fee : Nat) := 14",
                f"def quote{i} : Nat :=",
                f"  let total := entry{i} (fixed := (by rfl : {instance}))",
            ]
        )
        inputs = f"{STAMP} {FEE}" if i < len(EXAMPLES) else f"{FEE} {STAMP} 4"
        call = "  total " + inputs
        sites.append((len(lines) + 1, call.index(FEE) + FEE.index("sorry") + 1))
        lines.extend([call, f"#guard quote{i} == 14"])
    return "\n".join(lines) + "\n", sites


def review(source, baseline=None):
    return assess({"Fees.lean": source}, Policy(dependencies=1), baseline)


class FeeArguments(unittest.TestCase):
    def visible(self, report, sites):
        self.assertEqual(locations(report), sites)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertEqual(gate(report, fail_on="error")["passed"], not sites)
        for values in references(report).values():
            self.assertNotIn("auditValue", values)
        for fmt in ("text", "markdown", "json", "sarif", "html"):
            self.assertNotIn("_signedNote", render(report, fmt))

    def inspect(self, reader):
        text, sites = prices()
        report = reader(text)
        self.visible(report, sites)
        self.assertEqual(report["summary"]["checks"], len(sites))
        fixed = reader(text.replace(FEE, "4"))
        self.visible(fixed, [])
        self.assertEqual(fixed["summary"]["checks"], len(sites))

    def test_source(self):
        self.inspect(review)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate)

    def test_gate(self):
        complete = PRICING + "  finish True.intro 4\n"
        revised = complete.replace("True.intro", STAMP)
        baseline = review(complete)
        receipt = review(revised, baseline)
        self.visible(receipt, [])
        self.assertEqual(receipt["score"], baseline["score"])
        self.assertEqual(receipt["comparison"]["new"], 0)
        self.assertTrue(gate(receipt, thresholds={"cohesion": 100})["passed"])
        missing = review(complete.replace(" 4\n", " " + FEE + "\n"), baseline)
        self.visible(missing, [(8, 31)])
        self.assertEqual(missing["comparison"]["new"], 1)
        repaired = review(complete, missing)
        self.visible(repaired, [])
        self.assertEqual(repaired["comparison"]["resolved"], 1)

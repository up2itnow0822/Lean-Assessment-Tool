"""Check direct applications in equality types, in both proof and program positions."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

CLAIMS = """set_option linter.unusedVariables false
def keepItem {α : Sort u} (stamp : Nat) (item : α) : α := item
def label {α : Sort u} (x : α) := x
def liftItem {α : Sort u} (x : α) : PLift α := ⟨x⟩
def reusable := @keepItem
def equalItems {α : Sort u} (a b : α) : Prop := a = b
def chargeCode := 4

def invoice (value : Nat) (ok : keepItem chargeCode value = value) := value
def amount (value : Nat) (ok : keepItem (by exact sorry) value = value) := value
def credit (value : True) (ok : keepItem chargeCode value = value) := 11
def paid (value : True)
    (ok : keepItem (by let _onlyInEvidence := chargeCode; exact sorry) value = value) := 11
def proofAlias (value : True) (ok : reusable (item := value) chargeCode = value) := 11
def sameAlias (value : Nat) (ok : reusable (item := value) chargeCode = value) := 11
def reverseTest (value : True) (ok : value = keepItem 4 value) := 11
def deep (value : True) (ok : keepItem chargeCode (label value) = value) := 11
def linked (value : Nat) (ok : keepItem chargeCode (label value) = value) := 11
def fixed (value : True) (ok : @keepItem True chargeCode value = value) := 11
def fixedEq (value : True) (ok : @Eq True (keepItem chargeCode value) value) := 11
def predicate (value : True) (ok : equalItems value value) := 11
def structureUse (value : True) (ok : liftItem value = ⟨value⟩) := 11
def typeUse (value : Prop) (ok : keepItem chargeCode value = value) := 11
def different (value : True) (ok : keepItem chargeCode value = value) (value : Nat)
    (cost : keepItem chargeCode value = value) := 11
def earlier (value : True) (ok : keepItem chargeCode value = value) (value : Nat) := 11
def localName (keepItem : Nat → True → Nat) (value : True) (ok : keepItem chargeCode value = 1) := 11
"""

EDGES = {
    "invoice": {"keepItem", "chargeCode"},
    "amount": {"keepItem"},
    "credit": set(),
    "paid": set(),
    "proofAlias": set(),
    "sameAlias": {"reusable", "chargeCode"},
    "reverseTest": set(),
    "deep": set(),
    "linked": {"keepItem", "label", "chargeCode"},
    "fixed": set(),
    "fixedEq": set(),
    "predicate": {"equalItems"},
    "structureUse": {"liftItem"},
    "typeUse": {"keepItem", "chargeCode"},
    "different": {"keepItem", "chargeCode"},
    "earlier": set(),
    "localName": {"chargeCode"},
}


class SignatureProofs(unittest.TestCase):
    def inspect(self, report):
        self.assertEqual(locations(report), [(10, 51)])
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        links = references(report)
        self.assertEqual({key: set(links[key]) for key in EDGES}, EDGES)
        for kind in ("text", "html", "markdown", "json", "sarif"):
            self.assertNotIn("_onlyInEvidence", render(report, kind))

    def test_source(self):
        self.inspect(assess({"Claims.lean": CLAIMS}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate(CLAIMS))

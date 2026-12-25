"""Check the remaining argument of a partial call across nested conditionals."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

CONDITIONS = [
    "if False then 0 else if True then k else 1",
    "if False then 0 else (if True then k else 1)",
    "if False then 0 else if False then 1 else k",
    "if False then 0 else (if False then 1 else k)",
    "if True then if False then 0 else k else 1",
    "if True then (if False then 0 else k) else 1",
    "if False then (if False then 2 else 1) else k",
    "if False then id 1 else k",
    "if h : True then k else 0",
    "if h : k = 7 then 7 else 0",
    "if k = 7 then 7 else 0",
]
FIXED = [
    "if True then (7 : Nat) else k",
    "if True then (if True then (7:Nat) else 1) else k",
    "if h : @Eq Nat k k then 7 else 1",
    "if True then (7:Nat) else if False then 0 else k",
]
PRIVATE = "(by let _hidden := rate; exact sorry)"


def menu():
    rows = ["set_option linter.unusedVariables false", "def rate := 7"]
    markers = []
    for i, term in enumerate(CONDITIONS + FIXED):
        expr = f"({term}) = 7"
        evidence = "(by decide : " + expr.replace("k", "7") + ")"
        inputs = PRIVATE
        if term in FIXED:
            evidence, inputs = "by simp", "(by exact sorry) " + PRIVATE
        line = f"  total {inputs}"
        if term in FIXED:
            markers.append((len(rows) + 4, line.index("sorry") + 1))
        rows.extend(
            [
                f"def billing{i} (n : Nat) (k : Nat := n) (ok : {expr}) (_signed : True) := 11",
                f"def bill{i} : Nat :=",
                f"  let total := billing{i} (ok := {evidence})",
                line,
                f"#guard bill{i} == 11",
            ]
        )
    return "\n".join(rows) + "\n", markers


class NestedConditionals(unittest.TestCase):
    def compare(self, scan):
        source, markers = menu()
        for text, expected in ((source, markers), (source.replace("(by exact sorry)", "7"), [])):
            result = scan(text)
            self.assertEqual(locations(result), expected)
            self.assertEqual(result["summary"]["uncertain_regions"], 0)
            self.assertEqual(result["summary"]["checks"], len(CONDITIONS) + len(FIXED))
            self.assertEqual(gate(result, fail_on="error")["passed"], not expected)
            for names in references(result).values():
                self.assertNotIn("rate", names)
            for kind in ("text", "json", "markdown", "sarif", "html"):
                self.assertNotIn("_hidden", render(result, kind))

    def test_source(self):
        self.compare(lambda text: assess({"Billing.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)

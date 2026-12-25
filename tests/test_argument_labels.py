"""Binding by a label must preserve the value that supplies a default's type."""

import shutil
import unittest
from itertools import permutations

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

HELPERS = """set_option linter.unusedVariables false
def relay {α : Sort u} (item : α) : α := item
def relayAlias := @relay
def again := @relayAlias
def identityAlias := @id
def direct {α : Sort u} : α → α := fun x => x
def arrow : {α : Sort u} → α → α := fun x => x
def labelledAmount : {α : Sort u} → (balance : α) → α := fun x => x
def checked : ∀ {α : Sort u}, α → α := fun x => x
def paired {α : Sort u} (left : α) : (right : α) → Prop := fun y => left = y
def pairAlias := @paired
"""
FORMS = (
    "id (a := tally) = tally",
    "id (a := tally) (α := _) = tally",
    "_root_.id (a := (tally)) = tally",
    "(id (a := tally)) = tally",
    "identityAlias (a := tally) = tally",
    "direct tally = tally",
    "arrow tally = tally",
    "labelledAmount (balance := tally) = tally",
    "checked tally = tally",
    "relay (item := tally) = tally",
    "relayAlias (item := tally) = tally",
    "again (item := tally) = tally",
    "paired (right := tally) (left := tally)",
    "pairAlias (left := tally) (right := tally)",
)
FIXED = (
    "id (a := tally) (α := Nat) = tally",
    "id (α := Nat) (a := tally) = tally",
    "identityAlias (a := tally) (α := Nat) = tally",
    "@direct Nat tally = tally",
    "arrow (α := Nat) tally = tally",
    "labelledAmount (balance := tally) (α := Nat) = tally",
    "checked (α := Nat) tally = tally",
    "again (item := tally) (α := Nat) = tally",
    "pairAlias (α := Nat) (right := tally) (left := tally)",
)
PRIVATE = "(by let _invoiceMemo := ticketCode; exact sorry)"
HOLE = "(by exact sorry)"


def ledger():
    definitions = ["set_option linter.unusedVariables false", "def ticketCode := 811"]
    calls = []
    errors = []
    for i, form in enumerate(FORMS + FORMS + FIXED):
        first, last, sample = (
            ("True", "Nat", "True.intro")
            if len(FORMS) <= i < 2 * len(FORMS)
            else ("Nat", "True", "9")
        )
        definitions.append(
            f"def post{i} (start : {first}) (tally : {first} := start) "
            f"(agrees : {form}) (last : {last}) := 13"
        )
        evidence = "(rfl : " + sample + " = " + sample + ")"
        inputs = PRIVATE
        if form in FIXED:
            evidence, inputs = "rfl", HOLE + " " + PRIVATE
        elif last == "Nat":
            inputs = HOLE
        call = "  nextStep " + inputs
        if HOLE in inputs:
            errors.append((len(calls) + 3, call.index("sorry") + 1))
        calls.extend(
            [
                f"def posted{i} : Nat :=",
                f"  let nextStep := post{i} (agrees := {evidence})",
                call,
                f"#guard posted{i} == 13",
            ]
        )
    return "\n".join(definitions) + "\n", "\n".join(calls) + "\n", errors


class LabelledInputs(unittest.TestCase):
    def verify(self, report, expected):
        self.assertEqual(locations(report), expected)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(report["summary"]["checks"], 2 * len(FORMS) + len(FIXED))
        self.assertEqual(gate(report, fail_on="error")["passed"], not expected)
        for targets in references(report).values():
            self.assertNotIn("ticketCode", targets)
        for kind in ("html", "json", "text", "markdown", "sarif"):
            self.assertNotIn("_invoiceMemo", render(report, kind))

    def combined(self, review):
        defs, calls, errors = ledger()
        source = HELPERS + defs
        offset = source.count("\n")
        self.verify(review(source + calls), [(row + offset, col) for row, col in errors])
        self.verify(review(source + calls.replace(HOLE, "9")), [])

    def test_source(self):
        self.combined(lambda text: assess({"Accounts.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.combined(evaluate)

    def test_imports(self):
        defs, calls, errors = ledger()
        files = [
            ("Helpers.lean", HELPERS),
            ("Ledger.lean", "import Helpers\n" + defs),
            ("Client.lean", "import Ledger\n" + calls),
        ]
        for order in permutations(files):
            with self.subTest(order=[k for k, _ in order]):
                self.verify(assess(dict(order)), [(row + 1, col) for row, col in errors])

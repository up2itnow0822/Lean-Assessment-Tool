"""Applications that Lean turns into function values before the next call."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations

DATA = "(by exact sorry)"
PROOF = "(by let _receiptTrace := 8; exact sorry)"
REQUEST = """def price (fee : Nat := 7) (ok : True) : Nat := 8
def total : Nat :=
  let get := price
  get (by let _receiptTrace := 8; exact sorry)
#guard total == 8
"""


def paired(kind, domain, default, other, arg):
    yield f"namespace {kind}"
    yield "structure Card where"
    yield "  points : Nat"
    yield f"def debit (p : {domain} := {default}) (n : {other}) := 8"
    yield f"def credit (k : Nat) (p : {domain} := {default}) (n : {other}) := 8"
    yield f"def Card.pay (c : Card) (p : {domain} := {default}) (n : {other}) := 8"
    yield f"def bonus (p : optParam {domain} {default}) (n : {other}) := 8"
    for i, call in enumerate(
        (
            f"let use := debit; use {arg}",
            f"let use := debit; let use := use; use {arg}",
            f"let use := credit; use 1 {arg}",
            f"let use := bonus; {arg} |> use",
            f"let use := @debit; use {default} {arg}",
            f"let use := (@debit); let get := use; get {arg}",
            f"let use := (credit) 3; use {arg}",
            f"let use := (@credit 3); use {default} {arg}",
            f"let use := ((credit) (k := 4)); use <| {arg}",
            f"let use := c.pay; use {arg}",
            f"let use := (c).pay; use {arg}",
            f"let use := (c : Card).pay; use {arg}",
            f"let use := id (credit 3); use {arg}",
            f"let use := (id credit) 3; use {arg}",
            f"let use := @id _ debit; use {arg}",
            f"id debit {arg}",
            f"debit {default} {arg}",
            f"(debit) <| {arg}",
            f"{arg} |> (debit)",
        )
    ):
        yield f"def pay{i} (c : Card) : Nat :="
        yield f"  {call}"
        yield f"#guard pay{i} ⟨1⟩ == 8"
    yield f"end {kind}"


def dependent():
    yield "def vat (n : Nat) (hn : n = 3) (paid : True) := 8"
    yield "def tip (paid : True) (h : paid = True.intro) (n : Nat) := 8"
    yield "def cash (n : Nat) (bonus : Nat := n) (paid : True) := 8"
    yield "def bonus (n : Nat) (fee : optParam Nat n) (paid : True) := 8"
    for i, call in enumerate(
        (
            f"let use := vat (hn := (rfl : 3 = 3)); use {PROOF}",
            f"let use := tip (h := (rfl : True.intro = True.intro)); use {DATA}",
            f"let use := cash (bonus := 9); use {DATA} {PROOF}",
            f"let use := bonus (fee := 9); use {DATA} {PROOF}",
            f"let use := vat 3 (hn := rfl); use {PROOF}",
            f"let use := tip (h := rfl) True.intro; use {DATA}",
        )
    ):
        yield f"def bill{i} : Nat :="
        yield f"  {call}"
        yield f"#guard bill{i} == 8"


def cases():
    return (
        "\n".join(
            (
                "set_option linter.unusedVariables false",
                *paired("Amount", "True", "True.intro", "Nat", DATA),
                *paired("Receipt", "Nat", "7", "True", PROOF),
                *dependent(),
            )
        )
        + "\n"
    )


class FunctionDefaults(unittest.TestCase):
    def compare(self, reader):
        code = cases()
        holes = [
            (i, line.index(DATA) + DATA.index("sorry") + 1)
            for i, line in enumerate(code.splitlines(), 1)
            if DATA in line
        ]
        self.assertEqual(len(holes), 23)
        for text, expected in ((code, holes), (code.replace(DATA, "7"), [])):
            report = reader(text)
            self.assertEqual(locations(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], 44)
            self.assertEqual(gate(report, fail_on="error")["passed"], not expected)
            for fmt in ("json", "html", "sarif", "text", "markdown"):
                self.assertNotIn("_receiptTrace", render(report, fmt))

    def test_source(self):
        self.compare(lambda text: assess({"Fees.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)

    def test_editing_only_a_proof_preserves_the_grade(self):
        records = [
            assess({"Fees.lean": text}) for text in (REQUEST, REQUEST.replace(PROOF, "True.intro"))
        ]
        before, after = records
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(before["findings"], after["findings"])
        self.assertTrue(gate(before, fail_on="error")["passed"])
        self.assertNotIn("_receiptTrace", render(before, "json"))

"""Applications that Lean turns into function values before the next call."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

DATA = "(by exact sorry)"
PROOF = "(by let _receiptTrace := 8; exact sorry)"
REQUEST = """def price (fee : Nat := 7) (ok : True) : Nat := 8
def total : Nat :=
  let get := price
  get (by let _receiptTrace := 8; exact sorry)
#guard total == 8
"""


EXPLICIT = """set_option linter.unusedVariables false
def price (paid : optParam True True.intro) (item : Nat) := 8
def mark (item : optParam Nat 8) (paid : True) := 8
def rate (paid : optParam (2 = 2) rfl) (item : Nat) := 8
def sample₁ : Nat :=
  price (by let _voucherMark := 7; exact sorry) (by exact sorry)
def sample₂ : Nat :=
  mark (by exact sorry) (by let _voucherMark := 7; exact sorry)
def sample₃ : Nat :=
  let charge := @mark
  charge (by exact sorry) (by let _voucherMark := 7; exact sorry)
def sample₄ : Nat :=
  let charge := @rate
  charge (by let _voucherMark := 7; exact sorry) (by exact sorry)
#guard sample₁ == 8
#guard sample₂ == 8
#guard sample₃ == 8
#guard sample₄ == 8
set_option linter.unusedVariables false
namespace Ledger
abbrev optParam (_ : Type) (_ : Nat) := True
def price (p : optParam Nat 8) (n : Nat) := 8
def rebate (n : _root_.optParam Nat 8) (p : True) := 8
def deferred (f : _root_.optParam Nat 8 → Nat) (p : True) := 8
def amount : Nat :=
  let get := price
  get (by let _voucherMark := 3; exact sorry) (by exact sorry)
def proof : Nat :=
  let get := rebate
  get (by let _voucherMark := 3; exact sorry)
def charge : Nat :=
  let get := deferred
  get (by exact sorry) (by let _voucherMark := 3; exact sorry)
#guard amount == 8
#guard proof == 8
#guard charge == 8
end Ledger
namespace Local
def id (_ : Nat → Nat) (_ok : True) := 8
def debit (p : True := True.intro) (n : Nat) := 8
def pay : Nat :=
  let get := id debit
  get (by let _voucherMark := 1; exact sorry)
#guard pay == 8
end Local
"""


COHESION = """def receipt : Nat := 11
def issue (amount : Nat := 7) (_ok : True) : Nat := amount + 1
def invoice : Nat :=
  let applyFee := issue
  applyFee (by let _valid := receipt; trivial)
#guard invoice == 8
"""


def scan(code, policy=None):
    return assess({"Fees.lean": code}, policy=policy)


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
            f"id (@debit) {default} {arg}",
            f"id @debit {default} {arg}",
            f"_root_.id ((@debit)) {default} {arg}",
            f"(id (@debit)) {arg}",
            f"(@id _ (@debit)) {default} {arg}",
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
        self.assertEqual(len(holes), 28)
        for text, expected in ((code, holes), (code.replace(DATA, "7"), [])):
            report = reader(text)
            self.assertEqual(locations(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], 54)
            self.assertEqual(gate(report, fail_on="error")["passed"], not expected)
            for fmt in ("json", "html", "sarif", "text", "markdown"):
                self.assertNotIn("_receiptTrace", render(report, fmt))

    def explicit(self, reader):
        report = reader(EXPLICIT)
        self.assertEqual(
            locations(report), [(6, 59), (8, 18), (11, 20), (14, 60), (27, 57), (33, 17)]
        )
        self.assertEqual(report["summary"]["checks"], 8)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_voucherMark", render(report, "json"))

    def cohesion(self, reader):
        plain = COHESION.replace("let _valid := receipt; ", "")
        data = COHESION.replace("  applyFee (", "  receipt + applyFee (").replace("== 8", "== 19")
        for text in (plain, COHESION, data):
            report = reader(text, policy=Policy(dependencies=1))
            links = ["issue", "receipt"] if text == data else ["issue"]
            self.assertEqual(references(report)["invoice"], links)
            self.assertEqual(report["summary"]["checks"], 1)
            self.assertEqual(locations(report), [])
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(report, thresholds={"cohesion": 100})["passed"], text != data)
            self.assertNotIn("_valid", render(report, "json"))

    def test_source(self):
        self.compare(scan)
        self.explicit(scan)
        self.cohesion(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)
        self.explicit(evaluate)
        self.cohesion(evaluate)

    def test_cross_module_roles_are_stable_in_both_orders(self):
        library = """module
public def issued (fee : Nat := 2) (_ok : True) := fee + 1
public def total (_ok : True := True.intro) (amount : Nat) := amount
"""
        client = """import Fees
def approved : Nat :=
  let apply := issued
  apply (by let _receiptTrace := 4; exact sorry)
#guard approved == 3
def due : Nat :=
  let apply := total
  apply (by exact sorry)
"""
        files = [("Fees.lean", library), ("Bill.lean", client)]
        for order in (files, reversed(files)):
            r = assess(dict(order))
            self.assertEqual(locations(r), [(8, 19)])
            self.assertEqual(r["summary"]["uncertain_regions"], 0)
            self.assertNotIn("_receiptTrace", render(r, "html"))

    def test_editing_only_a_proof_preserves_the_grade(self):
        records = [
            assess({"Fees.lean": text}) for text in (REQUEST, REQUEST.replace(PROOF, "True.intro"))
        ]
        before, after = records
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(before["findings"], after["findings"])
        self.assertTrue(gate(before, fail_on="error")["passed"])
        self.assertNotIn("_receiptTrace", render(before, "json"))

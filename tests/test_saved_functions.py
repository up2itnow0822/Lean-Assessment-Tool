"""A local helper, a saved function and its exported form agree on the next input."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_function_defaults import DATA, PROOF
from .test_signature_order import locations


def local(primary, extra, value, hole):
    args = f"(fee : {primary} := {extra}) (step : {value})"
    helper = f"charge {args} : Nat := 8"
    direct = f"let use := charge\n  use {hole}"
    named = f"let use := charge (fee := {extra})\n  use {hole}"
    for form in ("let", "have", "let rec"):
        yield f"{form} {helper}\n  {direct}"
    yield f"{direct}\nwhere\n  {helper}"
    yield f"{named}\nwhere\n  {helper}"
    yield f"let {helper}\n  {named}"
    yield f"let charge : optParam {primary} {extra} → {value} → Nat := fun _ _ => 8\n  {direct}"
    yield f"let charge := fun (fee : optParam {primary} {extra}) (step : {value}) => 8\n  {direct}"


def sale(extra):
    for expression in (
        "charge",
        "(charge)",
        "id charge",
        "credit 3",
        "credit (m := 3)",
        "(credit) 3",
        "id (credit 3)",
        f"credit (fee := {extra}) 4",
    ):
        yield f"def applyFee := {expression}", ""
    yield "abbrev applyFee := credit 3", ""
    yield "def applyFee := @charge", extra + " "
    yield "def applyFee := @credit 3", extra + " "
    yield f"def applyFee := credit (fee := {extra})", "3 "


def examples():
    yield "set_option linter.unusedVariables false"
    for space, primary, extra, value, hole in (
        ("Amount", "True", "True.intro", "Nat", DATA),
        ("Proof", "Nat", "7", "True", PROOF),
    ):
        yield f"namespace {space}"
        for i, body in enumerate(local(primary, extra, value, hole)):
            yield f"def cost{i} : Nat :=\n  {body}"
            yield f"#guard cost{i} == 8"
        args = f"(fee : {primary} := {extra}) (step : {value})"
        yield f"def charge {args} := 8"
        yield f"def credit (m : Nat) {args} := 8"
        for i, (alias, caller) in enumerate(sale(extra)):
            yield f"namespace Example{i}"
            yield alias
            yield f"def total : Nat := applyFee {caller}{hole}"
            yield "#guard total == 8"
            yield f"end Example{i}"
        yield f"end {space}"


class SavedFunctions(unittest.TestCase):
    def check_forms(self, reader):
        code = "\n".join(examples()) + "\n"
        holes = [
            (i, line.index("sorry") + 1)
            for i, line in enumerate(code.splitlines(), 1)
            if DATA in line
        ]
        self.assertEqual(len(holes), 20)
        for text, wanted in ((code, holes), (code.replace(DATA, "9"), [])):
            report = reader(text)
            self.assertEqual(locations(report), wanted)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], 40)
            self.assertEqual(gate(report, fail_on="error")["passed"], not wanted)
            self.assertNotIn("_receiptTrace", render(report, "json"))

    def test_source(self):
        self.check_forms(lambda text: assess({"Prices.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_forms(evaluate)

    def test_imported_function_values(self):
        fees = """module
public def charge (m : Nat) (_ok : True := True.intro) (amount : Nat) := m + amount
public def issue (m : Nat) (fee : Nat := 3) (_ok : True) := m + fee
public def price := charge (m := 3)
public def proof := issue 3
"""
        shop = """import Fees
def total : Nat := price (by exact sorry)
def approved : Nat := proof (by let _receiptTrace := 1; exact sorry)
#guard approved == 6
"""
        for items in (
            [("Fees.lean", fees), ("Shop.lean", shop)],
            [("Shop.lean", shop), ("Fees.lean", fees)],
        ):
            report = assess(dict(items))
            self.assertEqual(locations(report), [(2, 36)])
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertNotIn("_receiptTrace", render(report, "json"))

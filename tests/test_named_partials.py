"""A local partial call can fill named arguments and omitted defaults."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations


def examples():
    lines = ["set_option linter.unusedVariables false"]
    for kind, typ, other, supplied, arg in (
        ("Price", "Nat", "True", "True.intro", "by exact sorry"),
        ("Receipt", "True", "Nat", "7", "by let _deskNote := 8; exact sorry"),
    ):
        lines.extend(
            (
                f"namespace {kind}",
                f"def charge (item : {typ}) (paid : {other}) := 8",
                f"def refund (paid : {other}) (item : {typ}) := 8",
                f"def bill (paid : {other}) (item : {typ}) (fee : Nat) := 8",
                f"def voucher (paid : {other} := {supplied}) (item : {typ}) (fee : Nat) := 8",
                f"def receipt (fee : Nat) (paid : {other} := {supplied}) (item : {typ}) := 8",
                f"def fixed (fee : Nat) (paid : optParam {other} {supplied}) (item : {typ}) := 8",
                f"def tagged {{α : Type}} (x : α) (item : {typ}) := 8",
            )
        )
        for i, init in enumerate(
            (
                f"charge (paid := {supplied})",
                f"((charge (paid := {supplied})))",
                f"refund (paid := {supplied})",
                f"bill {supplied} (fee := 4)",
                f"bill (fee := 4) {supplied}",
                f"bill (fee := 4) (paid := {supplied})",
                f"bill (fee := 4)\n  let use := use (paid := {supplied})",
                "voucher (fee := 5)",
                "receipt 7",
                "fixed (fee := 6)",
                "tagged (x := 6)",
                f"(fun (item : {typ}) (fee : Nat) => 8)\n  let use := use (fee := 3)",
            )
        ):
            name = f"price{i}"
            call = f"use ({arg})" if i % 2 else f"({arg}) |> use"
            lines.extend(
                (
                    f"def {name} : Nat :=",
                    f"  let use := {init}",
                    f"  3 + ({call})",
                    f"#guard {name} == 11",
                )
            )
        lines.append(f"end {kind}")
    return "\n".join(lines) + "\n"


class NamedPartials(unittest.TestCase):
    def compare(self, reader):
        code = examples()
        holes = [
            (n, line.index("sorry") + 1)
            for n, line in enumerate(code.splitlines(), 1)
            if "by exact sorry" in line
        ]
        self.assertEqual(len(holes), 12)
        for text, expected in ((code, holes), (code.replace("by exact sorry", "2"), [])):
            r = reader(text)
            self.assertEqual(locations(r), expected)
            self.assertEqual(r["summary"]["checks"], 24)
            self.assertEqual(r["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(r, fail_on="error")["passed"], not expected)
            for fmt in ("text", "markdown", "json", "html", "sarif"):
                self.assertNotIn("_deskNote", render(r, fmt))

    def test_source(self):
        self.compare(lambda text: assess({"Invoices.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)

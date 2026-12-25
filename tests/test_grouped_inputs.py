"""Only an entire grouped initializer can stand for a callback."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations

DEBIT = """section
variable (Paid : Nat)
def bill : let Paid := True; Nat → let Count := Paid; Count → Nat := fun _ _ => 6
def receipt := bill 7 (by let _voucherMark := 7; exact sorry)
#guard bill 2 True.intro == 6
end
"""
VALUE = """section
variable (Paid : Nat)
def invoice (base : Nat) : let Paid := True; let Count := Nat; Paid → Count → Nat :=
  fun _ count => base + count
def subtotal := invoice 3 True.intro (by exact sorry)
#guard invoice 3 True.intro 7 == 10
end
"""


def examples():
    lines = ["set_option linter.unusedVariables false"]
    for kind, typ in (("Input", "Nat"), ("Proof", "True")):
        lines.extend(
            (
                f"def read{kind} (_ : {typ}) := 8",
                f"def add{kind} (n : Nat) (_ : {typ}) := n",
            )
        )
        for i, init in enumerate(
            (
                f"fun (_ : {typ}) => 8",
                f"read{kind}",
                f"add{kind} 8",
                f"(fun (_ : {typ}) => 8)",
                f"(read{kind})",
                f"(add{kind} 8)",
                f"((fun (_ : {typ}) => 8))",
                f"((read{kind}))",
                f"((add{kind} 8))",
            )
        ):
            body = "by exact sorry" if typ == "Nat" else "by let _paperStub := 7; exact sorry"
            name = f"bill{kind}{i}"
            lines.extend(
                (
                    f"def {name} : Nat :=",
                    f"  let process := {init}",
                    f"  3 + (({body}) |> process)",
                    f"#guard {name} == 11",
                )
            )
    return "\n".join(lines) + "\n"


class GroupedInputs(unittest.TestCase):
    def compare(self, reader):
        src = examples()
        holes = [(i, 18) for i, line in enumerate(src.splitlines(), 1) if "by exact sorry" in line]
        self.assertEqual(len(holes), 9)
        for text, expected, checks in ((src, holes, 18), (DEBIT, [], 1), (VALUE, [(5, 48)], 1)):
            with self.subTest(checks=checks, count=len(expected)):
                result = reader(text)
                self.assertEqual(locations(result), expected)
                self.assertEqual(result["summary"]["uncertain_regions"], 0)
                self.assertEqual(result["summary"]["checks"], checks)
                for kind in ("json", "html", "markdown", "text", "sarif"):
                    output = render(result, kind)
                    self.assertNotIn("_paperStub", output)
                    self.assertNotIn("_voucherMark", output)

    def test_source(self):
        self.compare(lambda text: assess({"Invoice.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.compare(evaluate)

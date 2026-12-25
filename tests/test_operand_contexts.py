"""Expression boundaries and scoped grammar decide whether a tactic supplies data."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations

SCOPED = """module
namespace Vouchers
public def certified (_ : True) (amount : Nat) := amount
scoped infixl:65 (priority := high) " + " => certified
end Vouchers
"""
GRAMMAR = """module
namespace Vouchers
public def certified (_ : True) (amount : Nat) := amount
scoped macro:65 (priority := high) x:term:66 " + " y:term:65 : term => `(certified $x $y)
end Vouchers
"""
CLIENT = """import Prices

def before : Nat := (by exact sorry) + (4 : Nat)
section
open scoped Vouchers
def rebate := (by let _receiptNote := 8; exact sorry) + (3 : Nat)
#guard rebate == 3
end
def after : Nat := (7 : Nat) + (by exact sorry)

open scoped Vouchers in
def localCost := (by let _inside := 9; exact sorry) + (6 : Nat)

def untilCost := open scoped Vouchers in (by let _inside := 4; exact sorry) + (6 : Nat)
def full := (by exact sorry) + (7 : Nat)
#guard untilCost == 6
#guard localCost == 6
"""

SURROUNDINGS = (
    "if X + n > 2 then n else 0",
    "match X + n with | 0 => 4 | other => other",
    "show Nat from X + n",
    "by exact X + n",
    "by\n  exact X + n",
    "let z := n * 2; X + n + z",
    "if 0 < X + n then n else 4",
    "if decide (0 < X + n) then n else 4",
    "if n == X + n then 1 else 0",
    "id <| X + n",
    "id $ X + n",
    "open Nat in X + n",
    "\n  let z := n + 3\n  X + n + z",
    "Id.run do\n    let c := n + 1\n    X + n + c",
    "Id.run do\n    let c := n + 1\n    return X + n + c",
)


def cases():
    proof = "(by let _voucherNote := 8; exact sorry)"
    lines = ["def fee (_ : True) : Nat := 3"]
    for i, template in enumerate(SURROUNDINGS):
        for role, value in (("data", "(by exact sorry)"), ("pass", "fee " + proof)):
            rhs = template.replace("X", value)
            gap = "" if rhs.startswith("\n") else " "
            lines.append(f"def {role}{i} (n : Nat) : Nat :={gap}{rhs}")
    lines.extend(
        [
            "def continued (n : Nat) := fee",
            f"  {proof} + n",
            "def nextAmount := let quote := fee",
            f"                  quote {proof} + 1",
            "#guard continued 4 == 7",
            "#guard nextAmount == 4",
        ]
    )
    return "\n".join(lines) + "\n"


class OperandContexts(unittest.TestCase):
    def check_arithmetic(self, report):
        expected = [
            (i, line.index("sorry") + 1)
            for i, line in enumerate(cases().splitlines(), 1)
            if "by exact sorry" in line
        ]
        self.assertEqual(len(expected), len(SURROUNDINGS))
        self.assertEqual(locations(report), expected)
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(report["summary"]["embedded_excluded"], len(expected) + 2)
        self.assertNotIn("_voucherNote", render(report, "json"))

    def test_source(self):
        self.check_arithmetic(assess({"Review.lean": cases()}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_arithmetic(evaluate(cases()))

    def test_imported_scopes(self):
        for module in SCOPED, GRAMMAR:
            project = {"Prices.lean": module, "Client.lean": CLIENT}
            for sources in project, dict(reversed(project.items())):
                report = assess(sources)
                self.assertEqual(locations(report), [(3, 31), (9, 42), (15, 23)])
                self.assertEqual(report["summary"]["checks"], 3)
                self.assertEqual(report["summary"]["uncertain_regions"], 3)
                for fmt in ("text", "html", "markdown", "sarif", "json"):
                    output = render(report, fmt)
                    self.assertNotIn("_receiptNote", output)
                    self.assertNotIn("_inside", output)

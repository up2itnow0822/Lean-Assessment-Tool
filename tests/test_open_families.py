"""Check namespace and result classification together against the compiler."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess

from .test_assertions import evaluate

PREAMBLE = """namespace Ledger
abbrev Money := Nat
abbrev Amount := Money
abbrev Cost : Type := Amount
abbrev Batch := List Amount
abbrev Entries := List
abbrev Row (n : Nat) := Fin n
abbrev Rows (n : Nat) := List (Row n)
abbrev Accepted (n : Nat) : Prop := n > 0
abbrev Pass := True
abbrev Approved := Pass
structure Report where
  charge : Amount
inductive Result where
  | passed
  | due
inductive Active : Prop where
  | yes
end Ledger
def charge := 4
"""
DATA = (
    "Money",
    "Amount",
    "Cost",
    "Batch",
    "Entries Nat",
    "Row 3",
    "Rows 3",
    "Report",
    "Result",
)
PROOFS = ("Accepted 3", "Pass", "Approved", "Active")
FORMS = (
    "show TYPE by exact sorry",
    "show TYPE from (have row := sorry; row)",
    "(by exact sorry : TYPE)",
    "show TYPE by { exact (have row := sorry; row) }",
)


def families():
    lines: list[str] = [*PREAMBLE.splitlines()]
    expected = {}
    holes = []
    types = DATA + PROOFS
    for i, j, k in product(range(len(types)), range(len(FORMS)), range(2)):
        kind = types[i]
        prefix = "open Ledger in " if k else ""
        shown = kind if k else f"Ledger.{kind}"
        value = FORMS[j].replace("TYPE", shown)
        name = f"check{i}_{j}_{k}"
        lines.extend([f"def {name} : Nat :=", f"  let _unused := {prefix}{value}", "  charge"])
        if kind in DATA:
            expected[name] = ["Ledger." + kind.split()[0], "charge"]
            holes.append((len(lines) - 1, lines[-2].index("sorry") + 1, "COR001"))
        else:
            expected[name] = ["charge"]
            lines.append(f"#guard {name} == 4")
    return "\n".join(lines) + "\n", expected, holes


class OpenFamilies(unittest.TestCase):
    def check(self, reader):
        text, expected, holes = families()
        self.assertEqual((len(expected), len(holes)), (104, 72))
        report = reader(text)
        summary = report["summary"]
        self.assertEqual((summary["checks"], summary["embedded_excluded"]), (32, 32))
        self.assertFalse(summary["uncertain_regions"])
        self.assertFalse(summary.get("unconfirmed_checks"))
        actual = [
            (d["line"], d["column"], d["rule"])
            for d in report["findings"]
            if d["severity"] == "error" or d["rule"] == "FMT004"
        ]
        self.assertEqual(actual, holes)
        links = {
            unit["name"]: unit["references"]
            for unit in report["files"][0]["declarations"]
            if unit["name"] in expected
        }
        self.assertEqual(links, expected)

    def test_source(self):
        self.check(lambda text: assess({"Family.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.check(evaluate)

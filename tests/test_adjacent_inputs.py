"""An adjacent projection belongs to one argument, including for proof receivers."""

import shutil
import unittest
from itertools import product

from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_inputs import OK, OP, PROOF, SENSITIVE_PROOF, SENSITIVE_VALUE, VALUE
from tests.test_signature_order import locations, references

HEADER = """def accountID : Nat := 17
def amount (n : Nat) (_unit : 7 = 7) (_ok : True) (fee : Nat) := n + fee
def units : List Nat := [3]
def bins : Array (List Nat) := #[units]
def permit (h : 7 = 7) := h
"""


def billed(value, proof):
    same = proof.replace("True.intro", "rfl")
    lines: list[str] = [HEADER.rstrip()]
    prefixes = ("units[0]", "bins[0][0]", "bins[0]![0]!", "(units.head!).pred.succ")
    equalities = (f"(permit {same}).symm", f"((permit {same}).symm).symm")
    prices = (value, f"({value} : Nat).succ", f"[{value}][0]!")
    for i, (prefix, evidence, price) in enumerate(product(prefixes, equalities, prices), 1):
        name = f"cost{i}"
        lines.append(f"def {name} := amount {prefix} {evidence} {proof} {price}")
        if value != VALUE:
            lines.append(f"#guard {name} == {10 if price.endswith('.succ') else 9}")
    return "\n".join(lines) + "\n"


class AdjacentInputs(unittest.TestCase):
    def verify(self, reader):
        repaired = {}
        for value, proof in (
            (VALUE, PROOF),
            ("6", OK),
            ("6", SENSITIVE_PROOF),
            (SENSITIVE_VALUE, OK),
        ):
            text = billed(value, proof)
            report = reader(text)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"].get("checks", 0), 0 if value == VALUE else 24)
            holes = []
            sensitive = []
            refs = references(report)
            for i, row in enumerate(text.splitlines(), 1):
                if not row.startswith("def cost"):
                    continue
                if value == VALUE:
                    holes.append((i, row.rindex("sorry") + 1))
                if value == SENSITIVE_VALUE:
                    sensitive.append((i, row.index(OP) + 1))
                targets = refs[row.split()[1]]
                self.assertEqual(targets, ["amount", "bins" if "bins[" in row else "units"])
            if value == "6":
                repaired[proof] = report["score"], refs
            self.assertEqual(locations(report), holes)
            alerts = [(f["line"], f["column"]) for f in report["findings"] if f["rule"] == "SEC004"]
            self.assertEqual(alerts, sensitive)
            for fmt in ("text", "markdown", "json", "sarif", "html"):
                self.assertNotIn("_privateEntry", render(report, fmt))

        self.assertEqual(repaired[OK], repaired[SENSITIVE_PROOF])

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4")
    def test_compiler(self):
        self.verify(evaluate)

"""Keep Lean's list relations distinct from type ascriptions."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

RELATIONS = ("<+:", "<:+", "<:+:", "⊆")
TAILS = ("", " ∨ xs = []", " ∧ True", " ∨ True", " → xs = []")


def cases():
    lines = []
    target = []
    links = {"initial": []}
    lines.append("def initial : List Nat := [3]")
    for i, relation in enumerate(RELATIONS):
        for j, tail in enumerate(TAILS):
            name = f"evaluate{i}_{j}"
            condition = f"(sorry : List Nat) {relation} xs{tail}"
            lines.append(f"def {name} (xs : List Nat) : Bool := decide ({condition})")
            target.append((len(lines), lines[-1].index("sorry") + 1, "COR001"))
            links[name] = []
            name = f"use{i}_{j}"
            lines.append(
                f"def {name} (xs : List Nat) : Bool := decide (initial {relation} xs{tail})"
            )
            links[name] = ["initial"]
            name = f"evidence{i}_{j}"
            lines.extend(
                [
                    f"def {name} (xs : List Nat) : Nat :=",
                    f"  let _h := (sorry : initial {relation} xs{tail})",
                    "  7",
                    f"#guard {name} [4] == 7",
                ]
            )
            links[name] = []
    return "\n".join(lines) + "\n", target, links


class ListRelations(unittest.TestCase):
    def compare(self, reader):
        text, target, links = cases()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error" or f["rule"] == "FMT004"
        ]
        self.assertEqual(actual, target)
        units = report["files"][0]["declarations"]
        self.assertEqual({r["name"]: r["references"] for r in units}, links)

    def test_positions_and_links(self):
        self.compare(lambda text: assess({"Sublist.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.compare(evaluate)

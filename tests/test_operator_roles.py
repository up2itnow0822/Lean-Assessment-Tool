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


SYMBOLS = ("<~:", "<:>", "<×:", "<:+:>", ":+:", "⊑:", "~:", "+:+", "<~:~>", "⊑~", "~+~", ":-:")


def declared():
    lines = ["abbrev Within (x y : Nat) : Prop := x = y", "def limit := 3"]
    for i, op in enumerate(SYMBOLS):
        lines.append(f'infix:50 " {op} " => Within')
        lines.append(f"def clean{i} (n : Nat) : Bool := decide (limit {op} n)")
        lines.append(f"#guard clean{i} 3")
        lines.append(f"def hole{i} (n : Nat) : Bool := decide ((sorry : Nat) {op} n ∨ n = 3)")
        lines.append(f"def hidden{i} (n : Nat) : Nat := let _p := (sorry : limit {op} n); n")
        lines.append(f"#guard hidden{i} 2 == 2")
    lines.append("def tight : Nat := (sorry:Nat)")
    lines.append("def ignored : Nat := let _p := (sorry:True); 4")
    lines.append("#guard ignored == 4")
    return "\n".join(lines) + "\n"


SCOPED = """abbrev Within (x y : Nat) : Prop := x = y
namespace Quant
scoped infix:50 " =:~ " => Within
end Quant
section
open scoped Quant
def scopedCheck (n : Nat) := decide ((sorry : Nat) =:~ n ∨ 0 = n)
def evidence (n : Nat) : Nat := let _h := (sorry : n =:~ 0); n
#guard evidence 1 == 1
local infix:50 " !: " => Within
def localCheck (n : Nat) := decide ((sorry : Nat) !: n ∨ 0 = n)
def localProof (n : Nat) : Nat := let _h := (sorry : n !: 0); n
#guard localProof 2 == 2
end
def picked (xs : List Nat) : Nat := (xs[0]!:Nat)
"""


class DeclaredOperators(unittest.TestCase):
    def scopes(self, reader):
        report = reader(SCOPED)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["rule"] in {"COR001", "FMT004"}
        ]
        self.assertEqual(actual, [(7, 39, "COR001"), (11, 38, "COR001"), (15, 44, "FMT004")])

    def compare(self, reader):
        self.scopes(reader)
        text = declared()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error" or f["rule"] == "FMT004"
        ]
        target = [
            (i, line.index("sorry") + 1, "COR001")
            for i, line in enumerate(text.splitlines(), 1)
            if line.startswith(("def hole", "def tight"))
        ]
        line, column, _ = target[-1]
        target.append((line, column + 5, "FMT004"))
        self.assertEqual(actual, target)
        units = report["files"][0]["declarations"]
        for d in units:
            if d["name"].startswith("clean"):
                self.assertIn("limit", d["references"])
            if d["name"].startswith("hidden"):
                self.assertNotIn("limit", d["references"])

    def test_source(self):
        self.compare(lambda text: assess({"Custom.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)

"""A scoped punctuation atom has the same meaning in command and term opens."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

INTRO = """abbrev Within (x y : Nat) : Prop := x = y
def limit := 3
namespace Quant
scoped infix:50 " ≛: " => Within
scoped infix:50 " !: " => Within
end Quant
namespace Extra
scoped infix:50 " <:~> " => Within
end Extra"""
FORMS = (
    "open scoped Quant in VALUE",
    "open Quant in VALUE",
    "open scoped Extra Quant in VALUE",
    "open scoped Extra in open scoped Quant in VALUE",
    "open scoped Quant in open scoped Extra in VALUE",
    "(open scoped Quant in VALUE)",
    "if n == n then open scoped Quant in VALUE else false",
    "match n with | 0 => false | _ => open scoped Quant in VALUE",
    "let flag := open scoped Quant in VALUE; flag",
    "let flag := open scoped Quant in VALUE\n  flag",
    "\n  open scoped Quant in\n    VALUE",
    "((open scoped Quant in VALUE), false).1",
    "(false, open scoped Quant in VALUE).2",
)
EXPRESSIONS = (
    "decide ((sorry : Nat) ≛: n ∨ n = 0)",
    "decide (limit ≛: n ∨ n = 0)",
    "let _h := (sorry : limit ≛: n); true",
    "let _h := show limit ≛: n from sorry; true",
)


def examples():
    lines: list[str] = [*INTRO.splitlines()]
    expected = {"limit": []}
    target = []
    for i, form in enumerate(FORMS):
        for j, expr in enumerate(EXPRESSIONS):
            name = f"fee{i}_{j}"
            expected[name] = ["limit"] if j == 1 else []
            source = form.replace("VALUE", expr)
            gap = "" if source.startswith("\n") else " "
            start = len(lines)
            lines.extend(f"def {name} (n : Nat) : Bool :={gap}{source}".splitlines())
            if j == 0:
                k = next(k for k in range(start, len(lines)) if "sorry" in lines[k])
                target.append((k + 1, lines[k].index("sorry") + 1, "COR001"))
            else:
                lines.append(f"#guard {name} 3")
    return "\n".join(lines) + "\n", expected, target


# The contiguous !: is a scoped operator in `active`. Outside that scope
# it is a list access followed by a type ascription without a space.
SIBLINGS = (
    INTRO
    + """
def outside (xs : List Nat) : Nat := (xs[0]!:Nat)
def after (xs : List Nat) : Nat := let condition := open scoped Quant in decide (limit ≛: 3)
  (xs[0]!:Nat)
def below (xs : List Nat) : Nat :=
  let condition := open scoped Quant in decide (limit ≛: 3)
  (xs[0]!:Nat)
def sibling (xs : List Nat) : Nat := (open scoped Quant in decide (limit ≛: 3), (xs[0]!:Nat)).2
def branch (xs : List Nat) : Nat := if xs.isEmpty then open scoped Quant in if decide (limit ≛: 3) then 1 else 2 else (xs[0]!:Nat)
def paired (xs : List Nat) : Nat := let _h := open scoped Quant in (sorry : 0 ≛: 0); (xs[0]!:Nat)
def other (xs : List Nat) : Nat := let _ := open scoped Extra in (xs[0]!:Nat); (xs[0]!:Nat)
def active (xs : List Nat) : Bool := open scoped Quant in decide (limit !: 3)
def last (xs : List Nat) : Nat := (xs[0]!:Nat)
"""
)


class ScopedAtoms(unittest.TestCase):
    def compare(self, reader):
        report = reader(SIBLINGS)
        target = [
            (i, k + 2, "FMT004")
            for i, line in enumerate(SIBLINGS.splitlines(), 1)
            for k in range(len(line))
            if line.startswith("!:Nat", k)
        ]
        self.assertEqual(len(target), 9)
        self.positions(report, target)
        text, expected, target = examples()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.positions(report, target)
        units = report["files"][0]["declarations"]
        calls = {r["name"]: r["references"] for r in units if r["name"] in expected}
        self.assertEqual(calls, expected)

    def positions(self, report, target):
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error" or f["rule"] == "FMT004"
        ]
        self.assertEqual(actual, target)
        self.assertFalse(report["summary"]["uncertain_regions"])

    def test_source(self):
        self.compare(lambda text: assess({"LocalOps.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)

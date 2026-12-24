import json
import unittest
from typing import Any

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.rules import DIMENSIONS, RULES
from lean_assess.scoring import gate

from .test_projection import report, rules


class RuleTests(unittest.TestCase):
    def test_every_source_rule_has_a_positive_example(self):
        programs = {
            "COR001": "def unfinished : Nat := sorry",
            "COR002": 'def f : Nat := panic! "oops"',
            "COR003": "def first (xs : List Nat) := xs[0]!",
            "COR004": "partial def loop (x : Nat) : Nat := loop x",
            "COR005": "def broken : Nat :=",
            "COR008": "def f := 0\ndef f := 1",
            "COR009": "axiom magic : Nat",
            "COR010": "def active : Bool := 1",
            "CON001": "def convert (b : Bool) := if b then true else false",
            "CON002": "def add1 (x : Nat) := let y := x + 1; y",
            "CON003": "def a (x : Nat) := (x+1)*(x+2)*(x+3)\ndef b (x : Nat) := (x+1)*(x+2)*(x+3)",
            "CON004": "import Std\nimport Std\ndef x := 1",
            "CON005": "def f (b : Bool) := if b then 1 else 1",
            "CON006": "def f (x : Nat) := id x",
            "CON007": "def flip (b : Bool) := if b then false else true",
            "CON008": "def rate (x : Nat) := if x == 0 then x / 60 else x / 60",
            "FMT001": "def x := 3   ",
            "FMT002": "def\tx := 5",
            "FMT003": "def n := " + "1" * 120,
            "FMT004": "def n:Nat:=3",
            "FMT005": "def pair := (1,2)",
            "FMT006": "def value : Nat :=\n            4",
            "FMT007": "def x := 1\n\n\n\n\ndef y := 2",
            "SEC001": "unsafe def fast := 1",
            "SEC002": "unsafe def x (b : Bool) : Nat := unsafeCast b",
            "SEC003": '@[extern "f"] opaque f : UInt64 → UInt64',
            "SEC004": "def f := IO.Process.output",
            "SEC005": "run_cmd pure ()",
            "SEC006": "def showMe := 1 -- \u202e",
            "SEC007": "def clear := IO.FS.removeDirAll",
            "SEC008": "unsafe def plugin := Lean.loadPlugin",
            "CLR001": "def publicName : Bool := false",
            "CLR002": "def value := 1",
            "CLR003": "def x (n : Nat) := match n with\n"
            + "\n".join(f" | {i} => {i}" for i in range(13)),
            "CLR004": "def sum : Nat :=\n" + "  1 +\n" * 51 + "  1",
            "CLR005": "def f (a b c d e f g : Nat) := a",
            "CLR007": "def debug (n : Nat) := dbg_trace n; n",
            "COH002": "\n".join(f"def item{i} := {i}" for i in range(8)),
            "COH003": "\n".join(f"def n{i} := {i}" for i in range(11))
            + "\ndef all := "
            + " + ".join(f"n{i}" for i in range(11)),
            "COH004": "\n".join(f"def item{i} := {i}" for i in range(41)),
        }
        self.assertEqual(
            set(RULES) - set(programs), {"COR006", "COR007", "COR011", "CLR006", "COH001"}
        )
        for k, text in programs.items():
            with self.subTest(rule=k):
                self.assertIn(k, rules(text))

    def test_no_false_signals_for_ordinary_code(self):
        code = """import Std

namespace Arithmetic

/-- Increment a natural number. -/
def inc (n : Nat) : Nat := n + 1

/-- Add two using the local operation. -/
def plusTwo (n : Nat) : Nat := inc (inc n)

theorem ignored : True := by sorry
end Arithmetic
"""
        r = report(code)
        self.assertEqual(r["score"]["overall"], 100)
        self.assertEqual(r["findings"], [])
        self.assertEqual(r["files"][0]["cohesion"]["links"], 1)

    def test_cycles_require_program_modules(self):
        sources = {"A.lean": "import B\ndef a := 1", "B.lean": "import A\ndef b := 2"}
        r = assess(sources)
        self.assertEqual(r["modules"]["cycle_groups"], [["A.lean", "B.lean"]])
        self.assertEqual(sum(d["rule"] == "COH001" for d in r["findings"]), 2)
        sources["B.lean"] = "import A\ntheorem proof : True := by sorry"
        self.assertEqual(assess(sources)["modules"]["cycle_groups"], [])
        self.assertFalse(
            assess({"Fmt/Init/App.lean": "import Init.App\ndef f := 1"})["modules"]["cycle_groups"]
        )

    def test_signed_off_import_variants(self):
        code = "module\npublic import Foo\nmeta import Foo\nimport all Foo\npublic def x := 1"
        self.assertNotIn("CON004", rules(code))

    def test_weights_caps_and_determinism(self):
        code = "unsafe def f:Nat:=sorry"
        r = report(code)
        self.assertEqual(r, report(code))
        self.assertLessEqual(r["score"]["overall"], 69)
        self.assertEqual(set(r["score"]["dimensions"]), set(DIMENSIONS))
        self.assertEqual(r["score"]["dimensions"]["security"], 88)
        self.assertEqual(r["score"]["dimensions"]["correctness"], 55)
        self.assertEqual(r["score"]["dimensions"]["formatting"], 92)
        self.assertEqual(r, json.loads(json.dumps(r)))

    def test_comparison_counts_changes_without_line_noise(self):
        r = report('def x := sorry\ndef y : Nat := panic! "a"')
        target = "theorem t : True := sorry\ndef x := sorry\n/-- A value. -/\ndef z : Nat := 42"
        new = assess({"Input.lean": target}, baseline=r)
        self.assertEqual(new["comparison"]["retained"], 3)
        self.assertEqual(new["comparison"]["resolved"], 2)
        self.assertEqual(new["comparison"]["new"], 0)
        self.assertTrue(gate(new, fail_on="error")["passed"])
        self.assertFalse(gate(new, minimum=85)["passed"])

    def test_policy_validation(self):
        cases: list[dict[str, Any]] = [
            {"weights": {}},
            {"ignore": ["XYZ"]},
            {"line_length": True},
            {"parameters": 0},
        ]
        for invalid in cases:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                Policy(**invalid)
        with self.assertRaisesRegex(ValueError, "policy"):
            assess(
                {"Input.lean": "def x := 3"}, Policy(line_length=50), baseline=report("def x := 1")
            )
        self.assertFalse(gate(report(""), minimum=10)["passed"])

    def test_rulebook_and_cli_share_the_catalog(self):
        from pathlib import Path

        from tools.rulebook import reference

        path = Path(__file__).resolve().parents[1] / "docs" / "rules.md"
        self.assertEqual(reference(), path.read_text(encoding="utf-8"))
        for item in RULES.values():
            self.assertIn(item.trigger, reference())
            self.assertIn(item.advice, reference())

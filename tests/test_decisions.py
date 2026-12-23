"""Distinguish numerical scores from review criteria in every human-readable format."""

import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from lean_assess.engine import assess
from lean_assess.scoring import gate

from .test_cli import cli


def routes(value: str) -> dict[str, str]:
    body = "".join(
        f"/-- First stop on route {i}. -/\ndef route{i} (xs : List Nat) : Nat := xs.headD {i}\n"
        for i in range(35)
    )
    return {
        "Route.lean": body + f"/-- First stop. -/\ndef first (xs : List Nat) : Nat := {value}\n"
    }


class DecisionTests(unittest.TestCase):
    def test_warning_at_a_rounded_hundred(self):
        previous = assess(routes("xs.headD 0"))
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "Route.lean").write_text(routes("xs.head!")["Route.lean"], encoding="utf-8")
            (root / "before.json").write_text(json.dumps(previous), encoding="utf-8")
            result = cli(
                "Route.lean",
                "--baseline",
                "before.json",
                "--fail-on",
                "warning",
                "--bundle",
                "review",
                cwd=root,
            )
            self.assertEqual(result.returncode, 1, result.stderr)
            output = root / "review"
            data = json.loads((output / "report.json").read_text(encoding="utf-8"))
            self.assertEqual(data["score"]["overall"], 100)
            self.assertEqual(data["comparison"]["score_delta"], 0)
            self.assertEqual(data["comparison"]["new"], 1)
            expected = "1 new finding at warning or higher"
            self.assertFalse(data["gate"]["passed"])
            self.assertEqual(data["gate"]["reasons"], [expected])
            self.assertIn(expected, result.stderr)
            for suffix in ("txt", "md", "html"):
                rendered = (output / f"report.{suffix}").read_text(encoding="utf-8")
                self.assertIn(expected, rendered)

    def test_gate_counts_and_empty_scope(self):
        data = assess({"A.lean": "def a : Nat := sorry\ndef b : Nat := sorry"})
        self.assertEqual(gate(data, fail_on="error")["reasons"], ["2 findings at error or higher"])
        self.assertTrue(gate(data)["passed"])
        empty = assess({"Proof.lean": "theorem p : True := sorry"})
        self.assertIsNone(empty["score"]["overall"])
        self.assertEqual(gate(empty, minimum=80)["reasons"], ["overall is unscored, minimum 80"])

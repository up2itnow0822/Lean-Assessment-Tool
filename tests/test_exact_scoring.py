"""Cross-check published tie rules with decimal arithmetic and real assessment outputs."""

import json
import unittest
from decimal import Decimal
from pathlib import Path
from tempfile import TemporaryDirectory

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.rules import DIMENSIONS
from lean_assess.scoring import gate

from .test_cli import cli


def lanes(units: int, warnings: int) -> str:
    """Each unchecked access costs 12 × 0.8 in correctness."""
    return "".join(
        f"/-- Receiving lane {i}. -/\ndef lane{i} (xs : List Nat) : Nat := xs.head!\n"
        if i <= warnings
        else f"/-- Fixed capacity of lane {i}. -/\ndef capacity{i} : Nat := {i}\n"
        for i in range(1, units + 1)
    )


class ExactScoringTests(unittest.TestCase):
    def test_exact_half_deductions_and_neighbours(self):
        ties = {
            32: (7, 11, 15),
            64: (14,),
            96: (1, 5, 33, 41, 49),
            160: (35,),
        }
        for target, cases in ties.items():
            for count in cases:
                penalty = Decimal("9.6") * count
                self.assertEqual(penalty * 5 / target % 1, Decimal("0.5"))
                for units in (target - 1, target, target + 1):
                    with self.subTest(units=units, warnings=count):
                        expected = 100 - round(penalty * 5 / units)
                        report = assess({"Booking.lean": lanes(units, count)})
                        self.assertEqual(report["summary"]["units"], units)
                        self.assertEqual(report["score"], report["files"][0]["score"])
                        score = report["score"]
                        self.assertEqual(score["penalties"]["correctness"], float(penalty))
                        self.assertEqual(score["dimensions"]["correctness"], expected)
                        self.assertTrue(
                            gate(report, thresholds={"correctness": expected})["passed"]
                        )

    def test_weighted_means_and_both_sides_of_a_tie(self):
        # One clarity deduction of four points. Exercise 99.5, both sides
        # of 98.5 and 97.5, with weights near the allowed upper limit.
        for clarity, cohesion, other, expected in (
            (250, 750, 250, 100),
            (749, 750, 125, 99),
            (750, 750, 125, 98),
            (751, 750, 125, 98),
            (1000, 200, 100, 98),
        ):
            with self.subTest(clarity=clarity):
                weights: dict[str, int] = dict.fromkeys(DIMENSIONS, other)
                weights.update(clarity=clarity, cohesion=cohesion)
                mean = 100 - Decimal(4 * clarity) / sum(weights.values())
                self.assertEqual(round(mean), expected)
                policy = Policy(weights=weights)
                report = assess({"Seats.lean": "def seats : Nat := 4"}, policy)
                self.assertEqual(report["score"]["overall"], expected)
                self.assertEqual(gate(report, minimum=99)["passed"], expected >= 99)

    def test_project_gate_and_exports_keep_separate_file_scores(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "A.lean").write_text(lanes(48, 1), encoding="utf-8")
            fixed = lanes(48, 0).replace("capacity", "stock")
            (root / "B.lean").write_text(fixed, encoding="utf-8")
            args = ["A.lean", "B.lean", "--min-dimension", "correctness=100"]
            result = cli(*args, "--bundle", "review", cwd=root)
            self.assertEqual(result.returncode, 0, result.stderr)
            out = root / "review"
            data = json.loads((out / "report.json").read_bytes())
            self.assertTrue(data["gate"]["passed"])
            self.assertEqual(data["score"]["dimensions"]["correctness"], 100)
            values = [row["score"]["dimensions"]["correctness"] for row in data["files"]]
            self.assertEqual(values, [99, 100])
            sarif = json.loads((out / "report.sarif").read_bytes())
            self.assertEqual(sarif["runs"][0]["properties"]["scores"], data["score"])
            markdown = (out / "report.md").read_text(encoding="utf-8")
            self.assertIn("| Correctness | 100 | 30 |", markdown)
            text = (out / "report.txt").read_text(encoding="utf-8")
            self.assertRegex(text, r"Correctness\s+100\s+weight 30")
            html = (out / "report.html").read_text(encoding="utf-8")
            boot = html.split('id="boot">', 1)[1].split("</script>", 1)[0]
            self.assertEqual(json.loads(boot)["report"], data)
            # The score passes. The independent severity gate must still fail.
            result = cli(*args, "--fail-on", "warning", cwd=root)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("1 finding at warning or higher", result.stderr)

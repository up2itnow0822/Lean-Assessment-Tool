"""Every assessment format should let the recipient reconstruct the active gate."""

import json
import unittest

from lean_assess.engine import assess
from lean_assess.policy import BOUNDS, Policy
from lean_assess.render import render
from lean_assess.scoring import gate


class PolicyReports(unittest.TestCase):
    def setUp(self):
        self.settings = Policy(
            source_roots=("lib",),
            ignore=("CLR001",),
            exclude=("*Test*", "generated/*"),
            line_length=76,
            declaration_lines=23,
            decisions=8,
            parameters=5,
            duplicate_tokens=10,
            cohesion_minimum=7,
            dependencies=9,
            public_limit=12,
        )

    def test_policy_and_explicit_gate_across_paths(self):
        code = "def count : Nat := sorry"
        first = assess({"lib/Invoice.lean": code}, self.settings)
        report = assess({"lib/Cart.lean": code}, self.settings, first)
        report["gate"] = gate(report, minimum=69, thresholds={"correctness": 55}, fail_on="warning")
        self.assertFalse(report["gate"]["passed"])
        for kind in ("text", "markdown"):
            result = render(report, kind)
            for key in BOUNDS:
                self.assertIn(f"{key}={getattr(self.settings, key)}", result)
            for expected in (
                "Gate failed",
                "fail on new findings at warning",
                "overall 69",
                "correctness 55",
                "*Test*",
                "generated/*",
                "CLR001",
                '"lib"',
                "1 possible move",
                "lib/Cart.lean:1",
                "Possible move from lib/Invoice.lean:1",
                "file outside scope",
            ):
                self.assertIn(expected, result)
        properties = json.loads(render(report, "sarif"))["runs"][0]["properties"]
        for name in ("policy", "gate", "comparison"):
            self.assertEqual(properties[name], report[name])

    def test_reproducible_pass(self):
        report = assess({"Input.lean": "def rate : Nat := 3"}, self.settings)
        report["gate"] = gate(report, minimum=100, thresholds={"clarity": 100}, fail_on="error")
        self.assertTrue(report["gate"]["passed"])
        for kind in ("text", "markdown"):
            result = render(report, kind)
            for expected in (
                "Gate passed",
                "fail on findings at error",
                "overall 100",
                "clarity 100",
            ):
                self.assertIn(expected, result)

    def test_unprintable_patterns_rejected(self):
        for marker in ("\n", "\r", "\u202e", "\u2028", "\x1b", "\x7f", "\0"):
            with self.subTest(marker=marker), self.assertRaisesRegex(ValueError, "Exclusion"):
                Policy(exclude=(f"Lib{marker}*.lean",))

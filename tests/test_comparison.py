"""Only comparable file sets have a meaningful score change."""

import copy
import unittest

from lean_assess.engine import assess
from lean_assess.render import render, sarif

PAIR = {
    "Queue.lean": "/-- First in queue. -/\ndef first (xs : List Nat) : Nat := xs.head!",
    "Review.lean": "/-- Pick the first. -/\ndef pick (xs : List Nat) : Nat := xs.head!",
}
FIXED = PAIR["Review.lean"].replace("xs.head!", "xs.headD 0")


class ComparisonTests(unittest.TestCase):
    def setUp(self):
        self.before = assess(PAIR)

    def test_only_resolution_with_a_shared_path(self):
        full = assess({**PAIR, "Review.lean": FIXED}, baseline=self.before)
        c = full["comparison"]
        self.assertEqual([c["new"], c["retained"], c["resolved"], c["out_of_scope"]], [0, 1, 1, 0])
        self.assertEqual(c["resolved_findings"][0]["path"], "Review.lean")
        self.assertEqual(c["resolved_findings"][0]["rule"], "COR003")
        self.assertEqual(c["resolved_findings"][0]["line"], 2)
        self.assertGreater(c["score_delta"], 0)
        self.assertNotIn("excerpt", c["resolved_findings"][0])
        self.assertIn("Score change +", render(full, "text"))

    def test_removed_and_new_paths(self):
        subset = assess(
            {"Review.lean": FIXED, "Next.lean": PAIR["Queue.lean"]}, baseline=self.before
        )
        c = subset["comparison"]
        self.assertEqual([c["new"], c["retained"], c["resolved"], c["out_of_scope"]], [1, 0, 1, 1])
        self.assertIsNone(c["score_delta"])
        self.assertEqual(c["missing_files"], ["Queue.lean"])
        self.assertEqual(c["added_files"], ["Next.lean"])
        self.assertEqual(sarif(subset)["runs"][0]["properties"]["comparison"], c)
        for kind in ("text", "markdown"):
            self.assertIn("Scope changed", render(subset, kind))
            self.assertIn("Queue.lean", render(subset, kind))

    def test_malformed_baseline_references(self):
        for key, value in (("path", "Absent.lean"), ("rule", "not a rule"), ("line", True)):
            bad = copy.deepcopy(self.before)
            bad["findings"][0][key] = value
            with self.assertRaises(ValueError):
                assess(PAIR, baseline=bad)
        self.before["findings"][0]["path"] = "Review.lean"
        with self.assertRaisesRegex(ValueError, "different"):
            assess(PAIR, baseline=self.before)

"""Check a programming regression, a proof edit and a repair against a second implementation."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.scoring import gate
from tests.test_assertions import evaluate, failures
from tools.assertion_study import REVISIONS, exercise


class ReadingsExercises(unittest.TestCase):
    def test_source_reports_scope_without_assertion_outcomes(self):
        original = None
        for name in REVISIONS:
            text, answers = exercise(name)
            result = assess({"Readings.lean": text})
            self.assertEqual(result["summary"]["checks"], len(answers))
            self.assertEqual(len(answers), 131)
            self.assertEqual(result["findings"], [])
            if original is None:
                original = result["score"]
            self.assertEqual(result["score"], original)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_all_five_revisions_against_the_python_answer_key(self):
        prior = None
        for name in REVISIONS:
            with self.subTest(revision=name):
                text, answers = exercise(name)
                report = evaluate(text, prior)
                failed = [(line, 1) for line, ok in answers.items() if not ok]
                self.assertEqual(failures(report), failed)
                self.assertEqual(len(failed), 21 if name in {"regression", "bad-proof"} else 0)
                self.assertNotIn("unconfirmed_checks", report["summary"])
                self.assertEqual(gate(report, fail_on="error")["passed"], name != "regression")
                if name == "bad-proof":
                    self.assertEqual(report["comparison"]["retained"], 21)
                if name == "repair":
                    self.assertEqual(report["comparison"]["resolved"], 21)
                prior = report

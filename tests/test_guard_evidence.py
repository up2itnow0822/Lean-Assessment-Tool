"""Treat unresolved local recursion as a limit of Lean's evidence, never as a grade."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate, failures

LOCAL = """#guard let rec opposite (b : Bool) : Bool := !b; opposite true
"""
NAMED = """/-- Reverse the supplied Boolean. -/
def opposite (b : Bool) : Bool := !b
#guard opposite true
"""


@unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
class CheckEvidenceTests(unittest.TestCase):
    def test_missing_evaluation_is_separate_from_gate_and_score(self):
        script = (
            """/-- Read the first flag. -/
def initial (flags : List Bool) : Bool := flags.headD false
"""
            + LOCAL
        )
        plain = assess({"Readings.lean": script})
        report = evaluate(script)
        self.assertNotIn("unconfirmed_checks", plain["summary"])
        self.assertEqual(report["summary"]["unconfirmed_checks"], 1)
        self.assertEqual(report["files"][0]["unconfirmed_check_locations"], [[3, 1]])
        self.assertEqual(plain["score"], report["score"])
        self.assertEqual(report["findings"], [])
        self.assertTrue(gate(report, fail_on="info")["passed"])
        for form in ("text", "markdown"):
            text = render(report, form)
            self.assertIn("Evaluation unconfirmed for 1 #guard check", text)
            self.assertIn("Readings.lean at 3:1", text)
            self.assertIn("Move the helper to a separate def", text)
            self.assertNotIn("opposite", text)
        run = json.loads(render(report, "sarif"))["runs"][0]
        self.assertEqual(run["results"], [])
        self.assertEqual(
            run["properties"]["unconfirmedChecks"]["locations"],
            [{"path": "Readings.lean", "positions": [[3, 1]]}],
        )

    def test_moving_the_function_exposes_the_failure_and_clears_the_notice(self):
        evidence = evaluate(LOCAL)
        self.assertEqual(evidence["summary"]["unconfirmed_checks"], 1)
        self.assertIsNone(evidence["score"]["overall"])
        before = evaluate(NAMED)
        self.assertEqual(failures(before), [(3, 1)])
        self.assertNotIn("unconfirmed_checks", before["summary"])
        after = evaluate(NAMED.replace("opposite true", "opposite false"), before)
        self.assertEqual(after["comparison"]["resolved"], 1)
        self.assertEqual(after["score"]["overall"], 100)

    def test_mixed_evidence_and_embedded_proofs(self):
        code = """/-- Return the certified reading. -/
def flag (b : Bool) (_h : True) : Bool := b
#guard flag true (by let rec privateProofAux (v : Bool) := !v; trivial)
theorem excluded : True := by
  let rec privateProofAux (v : Bool) := !v
  trivial
#guard false #guard let rec aux (v : Bool) := !v; aux false
#guard let rec faulty (v : Bool) : Nat := !v; faulty true == 4
#guard (let rec split (n : Nat) := n + n; split 7 == 12)
"""
        report = evaluate(code)
        self.assertEqual(report["summary"]["checks"], 5)
        self.assertEqual(report["summary"]["unconfirmed_checks"], 2)
        self.assertEqual(report["files"][0]["unconfirmed_check_locations"], [[7, 14], [9, 1]])
        self.assertEqual(failures(report), [(7, 1), (8, 1)])
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        self.assertNotIn("privateProofAux", render(report, "json"))
        self.assertNotIn("faulty", render(report, "json"))

    def test_ignoring_a_diagnostic_does_not_turn_it_into_an_unconfirmed_check(self):
        text = "#guard let rec faulty (b : Bool) : Nat := !b; faulty true == 4"
        report = evaluate(text, policy=Policy(ignore=("COR011",)))
        self.assertEqual(report["findings"], [])
        self.assertNotIn("unconfirmed_checks", report["summary"])

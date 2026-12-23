"""Treat unresolved local recursion as a limit of Lean's evidence, never as a grade."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate, failures

LOCAL = """#guard let rec opposite (b : Bool) : Bool := !b; opposite true
"""
NAMED = """/-- Reverse the supplied Boolean. -/
def opposite (b : Bool) : Bool := !b
#guard opposite true
"""
CERTIFIED = """/-- Preserve the reading. -/
def flag (b : Bool) (_h : True) : Bool := b
"""
EQUATIONS = """#guard let rec witness : Nat → True
         | 0 => trivial
         | n+1 => witness n
       flag true (witness 4)
#guard let rec witness : Nat → True | _ => trivial; flag true (witness 4)
"""


class LocalEquations(unittest.TestCase):
    def test_remove_equations_of_proofs_but_keep_data_equations(self):
        control = "#guard let rec read : Nat → Bool | _ => false; read 4"
        program = project(Source("Forms.lean", CERTIFIED + EQUATIONS + control))
        proof1, proof2, data = [tuple(t.value for t in check.tokens) for check in program.guards]
        self.assertNotIn("rec", proof1)
        self.assertEqual(proof1, proof2)
        self.assertIn("flag", proof1)
        self.assertIn("rec", data)
        self.assertIn("false", data)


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

    def test_term_do_tactic_and_mutual_recursion_have_visible_data_helpers(self):
        code = (
            CERTIFIED
            + """#guard Id.run do
  let rec invert (b : Bool) : Bool := !b
  return invert true
#guard (by
  let rec invert (b : Bool) : Bool := !b
  exact invert true : Bool)
#guard by
  let rec invert (b : Bool) := !b
  exact invert true
#guard let rec read : Nat → Bool | _ => false; read 4
#guard let rec w : True := trivial, read (n : Nat) := n; flag (read 5 == 4) w
#guard let rec left (n : Nat) := right n, right (n : Nat) := n; left 4 == 3
"""
        )
        report = evaluate(code)
        self.assertEqual(report["summary"]["checks"], 6)
        self.assertEqual(report["summary"]["unconfirmed_checks"], 6)
        self.assertEqual(
            report["files"][0]["unconfirmed_check_locations"],
            [[n, 1] for n in (3, 6, 9, 12, 13, 14)],
        )
        self.assertEqual(report["findings"], [])

    def test_proof_helpers_stay_hidden_across_elaboration_forms(self):
        code = (
            CERTIFIED
            + EQUATIONS
            + """#guard by
  let rec witness : Nat → True | _ => trivial
  exact flag true (witness 4)
#guard Id.run do
  let rec witness : Nat → True | _ => trivial
  return flag true (witness 4)
#guard let rec witness (_i : Nat) := True.intro; flag true (witness 4)
#guard flag true (by let rec hidden (n : Nat) := n; trivial)
#guard flag true (let rec hidden (n : Nat) := n; trivial)
"""
        )
        report = evaluate(code)
        self.assertEqual(report["summary"]["checks"], 7)
        self.assertNotIn("unconfirmed_checks", report["summary"])
        self.assertEqual(report["findings"], [])
        self.assertEqual(report["score"], evaluate(CERTIFIED)["score"])

"""Exercise executable assertions independently of the scored declarations."""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from lean_assess.compiler import elaborate
from lean_assess.engine import assess, assess_programs
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_cli import cli
from tools.guard_study import study


def evaluate(text: str, baseline: dict | None = None, policy: Policy | None = None) -> dict:
    source = Source("Readings.lean", text)
    program = project(source, elaborate(source))
    return assess_programs([program], policy or Policy(), baseline)


def failures(report: dict) -> list[tuple[int, int]]:
    return [(d["line"], d["column"]) for d in report["findings"] if d["rule"] == "COR011"]


SLOT = """/-- Return a bounded index. -/
def slot (n : Nat) (_valid : n < 10) : Nat := n
"""


class AssertionScopeTests(unittest.TestCase):
    def test_explicitly_unrun_when_lean_is_absent(self):
        text = '/-- A label. -/\ndef label : String := "#guard false"\n'
        text += "-- #guard false\n/- #guard 5 = 2 -/\n  #guard\n    3 == 4\n"
        result = cli("-", "--fail-on", "error", text=text, env={"PATH": ""})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("1 #guard check. Checks were not run.", result.stdout)
        self.assertIn("1 program unit", result.stdout)
        self.assertNotIn("COR011", result.stdout)

    def test_assertion_count_does_not_dilute_scores(self):
        source = "/-- Unfinished. -/\ndef count : Nat := sorry\n"
        plain = assess({"A.lean": source})
        many = assess({"A.lean": source + "#guard true\n" * 257, "B.lean": "#guard false"})
        self.assertEqual(many["score"], plain["score"])
        self.assertEqual(many["files"][0]["score"], plain["files"][0]["score"])
        self.assertIsNone(many["files"][1]["score"]["overall"])
        self.assertEqual(many["summary"]["checks"], 258)
        self.assertEqual(many["summary"]["program_lines"], 1)
        self.assertEqual(many["summary"]["units"], 1)
        self.assertEqual(many["findings"], plain["findings"])

    def test_quoted_command_and_similarly_named_directives_are_inert(self):
        text = """import Lean
macro "checkEmpty" : command => `(command| #guard false)
#guard_expr Nat = Nat
#guard_msgs (drop error) in
#guard true
#guard false #guard true
"""
        report = assess({"Check.lean": text})
        self.assertEqual(report["summary"]["checks"], 3)
        self.assertEqual(report["summary"]["units"], 1)


@unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
class ExecutableAssertions(unittest.TestCase):
    def test_command_locations_and_one_error_per_check(self):
        source = """namespace Mètre
  /-- Capacity. -/
  def capacité : Nat := 3
  #guard
    capacité == 4
  #guard true #guard 1 + 2 = 2
  theorem unused : False := by decide
  #guard "ROOM-ONLY-85722"
  #guard_msgs (drop error) in #guard false
  #guard true
end Mètre
"""
        text = "\ufeff" + source.replace("\n", "\r\n")
        report = evaluate(text)
        self.assertEqual(failures(report), [(4, 3), (6, 15), (8, 3)])
        self.assertEqual(report["summary"]["checks"], 6)
        self.assertEqual(report["summary"]["units"], 1)
        self.assertEqual(report["summary"]["program_lines"], 1)
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        self.assertEqual(report["score"]["severity"]["error"], 3)
        for finding in report["findings"]:
            self.assertEqual(finding["declaration"], "#guard")
            self.assertEqual(finding["evidence"], "compiler")
            self.assertEqual(finding["end_column"], finding["column"] + 6)
        for form in ("text", "json", "markdown", "sarif", "html"):
            output = render(report, form)
            self.assertIn("COR011", output)
            self.assertNotIn("ROOM-ONLY-85722", output)
        self.assertEqual(
            json.loads(render(report, "sarif"))["runs"][0]["properties"]["scope"]["checks"], 6
        )
        self.assertFalse(gate(report, fail_on="error")["passed"])

    def test_proof_changes_reordering_insertion_and_partial_repair(self):
        a = "#guard slot 2 (by decide) == 7"
        b = "#guard slot 3 (by decide) == 9"
        before = evaluate(SLOT + a + "\n" + b)
        self.assertEqual(failures(before), [(3, 1), (4, 1)])
        proof = "by\n    have proofNote419 : True := trivial\n    sorry"
        after = evaluate(SLOT + "-- reordered\n" + b.replace("by decide", proof), before)
        self.assertEqual(after["comparison"]["resolved"], 1)
        self.assertEqual(after["comparison"]["retained"], 1)
        self.assertEqual(after["comparison"]["new"], 0)
        self.assertEqual(after["findings"][0]["fingerprint"], before["findings"][1]["fingerprint"])
        self.assertEqual(after["comparison"]["resolved_findings"][0]["line"], 3)
        self.assertTrue(gate(after, fail_on="error")["passed"])
        for form in ("text", "json", "markdown", "sarif", "html"):
            self.assertNotIn("proofNote419", render(after, form))

    def test_proof_errors_and_runtime_errors_have_different_owners(self):
        text = (
            SLOT
            + """#guard slot 1 (by exact false) == 9
#guard slot 2 false == 2
#guard slot 3 (by skip) == 3
#guard slot (by sorry) (by sorry) == 2
#guard (by exact false : Bool)
set_option warningAsError true in
#guard slot 1 (by sorry) == 1
set_option warningAsError true in
#guard slot 1 (by sorry) == 2
/-- Read an unfinished input. -/
def pending : Nat := sorry
"""
        )
        report = evaluate(text)
        self.assertEqual(failures(report), [(6, 1), (7, 1), (11, 1)])
        self.assertEqual(
            [(d["rule"], d["line"]) for d in report["findings"][-1:]], [("COR001", 13)]
        )
        self.assertEqual(report["summary"]["findings"], 4)

    def test_failed_message_comparison_cannot_blame_an_adjacent_program(self):
        text = """/-- One spare. -/
def spare (load : Nat) : Nat := 1
#guard_msgs in
example : False := by
  have privateExample284 : True := trivial
  exact true
#guard spare 2 == 1
"""
        report = evaluate(text)
        self.assertEqual([(d["rule"], d["line"]) for d in report["findings"]], [("CLR006", 2)])
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        self.assertNotIn("privateExample284", render(report, "json"))

    def test_standalone_failure_gates_even_without_a_numeric_grade(self):
        text = "#guard 4 = 3\n"
        report = evaluate(text)
        self.assertIsNone(report["score"]["overall"])
        self.assertFalse(gate(report, fail_on="error")["passed"])
        self.assertEqual(failures(report), [(1, 1)])
        ignored = evaluate(text, policy=Policy(ignore=("COR011",)))
        self.assertEqual(ignored["summary"]["checks"], 1)
        self.assertTrue(gate(ignored, fail_on="error")["passed"])
        self.assertFalse(ignored["findings"])

    def test_independent_standard_parser_does_not_load_user_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Test.lean"
            path.write_text(
                "import Unavailable.Module\n#guard true\n#guard_msgs in #guard\n  false\n",
                encoding="utf-8",
            )
            result = study([path])
            self.assertFalse(result["differences"])
            self.assertFalse(result["parse_errors"])
            self.assertEqual(result["matched_checks"], 2)


ONE = "/-- One. -/\ndef one : Nat := 1"


@unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
class CommandRecovery(unittest.TestCase):
    def test_missing_terms_before_a_command_and_at_eof(self):
        text = ONE + "\n#guard one ==\n#guard one == 1\n#guard one ==\n-- result\n"
        report = evaluate(text)
        self.assertEqual(failures(report), [(3, 1), (5, 1)])
        self.assertFalse(gate(report, fail_on="error")["passed"])
        self.assertEqual(report["summary"]["checks"], 3)

    def test_incomplete_evidence_at_the_end_of_a_parser_range(self):
        text = (
            SLOT
            + """#guard slot 0 (by exact ) == 0
#guard slot 1 (show 1 < 10 from) == 1
#guard slot 2 (by
  exact
) == 2
#guard slot 3 (by
#guard false
"""
        )
        report = evaluate(text)
        self.assertEqual(failures(report), [(9, 1)])
        self.assertEqual(report["summary"]["findings"], 1)

    def test_recover_after_open_delimiters_without_scoring_a_broken_proof(self):
        text = (
            ONE
            + """
theorem done : True := (by trivial
#guard one == 2
#guard 3 == 2
#guard (one == 1
#guard 3 == 7
"""
        )
        report = evaluate(text)
        self.assertEqual(failures(report), [(4, 1), (5, 1), (6, 1), (7, 1)])
        self.assertEqual(report["summary"]["findings"], 4)
        for r in (report, assess({"Input.lean": text})):
            self.assertEqual(r["files"][0]["proof_ranges"], [[3, 3]])
            self.assertEqual(r["summary"]["checks"], 4)

    def test_following_executable_sits_outside_the_check(self):
        text = ONE + " #guard one == 1 #eval (true : Nat)"
        report = evaluate(text)
        for r in (assess({"Input.lean": text}), report):
            self.assertEqual(r["summary"]["checks"], 1)
            self.assertEqual(r["summary"]["units"], 2)
            self.assertIn("SEC005", {d["rule"] for d in r["findings"]})
            self.assertEqual(failures(r), [])
        error = report["findings"][0]
        self.assertEqual((error["rule"], error["column"]), ("COR006", 42))
        self.assertIn("#eval", error["declaration"])

    def test_fixed_keywords_without_a_space_keep_their_identity(self):
        text = (
            ONE
            + """
#guard!(one == 1)
#guardfalse
#guardtrue
#guard1 == 2
#guardBool.false
#guardone == 2
#guard(.true == false)
#guardr"example-983" == ""
#guard_expr Bool = Bool
#guard_msgs (drop error) in #guardfalse
"""
        )
        report = evaluate(text)
        self.assertEqual(failures(report), [(i, 1) for i in (3, 4, 6, 7, 8, 9, 10)])
        for r in (assess({"Input.lean": text}), report):
            self.assertEqual(r["summary"]["checks"], 9)
            self.assertNotIn("example-983", render(r, "json"))
        self.assertNotIn(
            "checks", assess({"A.lean": "#guard_msg_kind trace in #check true"})["summary"]
        )

    def test_command_wrappers_do_not_lengthen_the_previous_function(self):
        text = """namespace N
  /-- One. -/
  def one : Nat := 1
  set_option pp.all true in
  #guard one == 1
  /-- Count. -/
  def count : Nat := open Nat in succ 0
  open Nat in
  set_option pp.all true in
  #guard count == 1
end N
"""
        policy = Policy(declaration_lines=1)
        for r in (assess({"Input.lean": text}, policy), evaluate(text, policy=policy)):
            self.assertEqual(r["summary"]["checks"], 2)
            self.assertEqual(r["summary"]["program_lines"], 2)
            self.assertEqual([d["end_line"] for d in r["files"][0]["declarations"]], [3, 7])
            self.assertTrue(gate(r, fail_on="info")["passed"])


class AssertionIsolation(unittest.TestCase):
    def test_underscore_operands_and_unclosed_groups_do_not_become_excerpts(self):
        text = """namespace Meters
  /-- A room flag. -/
  def _empty : Bool := false
  #guard_empty == (let privateMeter4:Bool:=true; privateMeter4)
  /-- In progress. -/
  def count : Nat := (1
  #guard (let privateCount7:Bool:=true; privateCount7)
  #guard false
  theorem unread : True := (by trivial
  #guard true
end Meters
"""
        report = assess({"Open.lean": text})
        self.assertEqual(report["summary"]["checks"], 4)
        self.assertEqual(report["summary"]["program_lines"], 2)
        self.assertEqual(report["files"][0]["proof_ranges"], [[9, 9]])
        self.assertEqual([(d["rule"], d["line"]) for d in report["findings"]], [("COR005", 6)])
        for form in ("json", "html", "text", "markdown", "sarif"):
            result = render(report, form)
            self.assertNotIn("privateMeter4", result)
            self.assertNotIn("privateCount7", result)

    def test_indented_quotation_is_not_a_new_assertion(self):
        text = """import Lean
macro "verify" : command => `(command|
  #guard false)
  #guard_msgs (drop error) in #guard false
#guard_panic in #eval ()
#guard_expr True = True
"""
        report = assess({"Quote.lean": text})
        self.assertEqual(report["summary"]["checks"], 1)

    @unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
    def test_a_completed_proof_cannot_hide_the_missing_data_delimiter(self):
        text = """/-- A certified flag. -/
def flag (b : Bool) (_h : True) : Bool := b
#guard (flag true (by trivial)
#guard flag true (by trivial
#guard (flag false (by trivial)
"""
        report = evaluate(text)
        self.assertEqual(failures(report), [(3, 1), (5, 1)])
        self.assertEqual(report["summary"]["findings"], 2)
        self.assertFalse(gate(report, fail_on="error")["passed"])

    @unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
    def test_same_line_declarations_after_assertions_keep_their_diagnostics(self):
        text = """/-- Readiness flag. -/
def _flag : Bool := false
#guard_flag
#guard true structure Meter where n : Nat
#guard true instance : Inhabited Meter := ⟨{ n := true }⟩
#guard true inductive Colour where | red | blue
#guard true initialize load : Nat ← pure true
"""
        review = evaluate(text)
        for r in (review, assess({"Flags.lean": text})):
            self.assertEqual(r["summary"]["checks"], 5)
            self.assertEqual(r["summary"]["units"], 5)
            self.assertEqual([d["line"] for d in r["findings"] if d["rule"] == "SEC005"], [7])
        errors = [(d["line"], d["rule"]) for d in review["findings"] if d["severity"] == "error"]
        self.assertEqual(errors, [(3, "COR011"), (5, "COR006"), (7, "COR006")])

    def test_check_operands_keep_ordinary_names_and_end_before_syntax_commands(self):
        text = """/-- Ordinary helper. -/
def constant (x : Nat) : Bool := x == 7
/-- Uses an ordinary name. -/
def usesConstant (x : Nat) : Bool := constant x
#guard constant 7
#guard !constant 5
#guard true syntax "seven" : term
#guard true macro "twelve" : term => `(12)
#guard true infix:40 " ** " => Nat.add
"""
        r = assess({"Terms.lean": text})
        self.assertEqual(r["summary"]["checks"], 5)
        self.assertEqual(
            [d["kind"] for d in r["files"][0]["declarations"]],
            ["def", "def", "syntax", "macro", "infix"],
        )
        self.assertFalse(any(d["rule"] == "COR009" for d in r["findings"]))

"""Keep assertion expressions together across punctuation, names and line wraps."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate, failures

WORDS = (
    "constant",
    "corollary",
    "fact",
    "initialize_simps_projections",
    "lemma",
    "module",
    "prelude",
    "proposition",
    "register_builtin_option",
    "register_option",
    "syntax_cat",
    "universes",
    "variable?",
    "_infos",
    "_widgets",
    "_widgetsEnabled",
    "_msg_kind",
    "_msg_kindStatus",
    "_Δ",
)

COMPACT = """namespace Menu
  /-- Is the panel enabled? -/
  def _widgetsEnabled : Bool := false
  #guard_widgetsEnabled == (let privateMenu670:Bool:=true; privateMenu670)
  #guard_msgsin #guard true
  #guard_exprtrue = true
end Menu
"""


class GuardOperands(unittest.TestCase):
    def test_overlapping_names_in_first_and_later_arguments(self):
        for name in WORDS:
            with self.subTest(name=name):
                text = f"""/-- Test for seven. -/
def seven (n : Nat) : Bool := n == 7
/-- Apply a predicate. -/
def {name} (test : Nat → Bool) (n : Nat) : Bool := test n
#guard
  {name} seven (let secretReading458:Nat:=7; secretReading458)
#guard true &&
{name} seven (7)
#guard {name} seven (7)
"""
                report = assess({"Names.lean": text})
                self.assertEqual(report["summary"]["units"], 2)
                self.assertEqual(report["summary"]["program_lines"], 2)
                self.assertEqual(report["summary"]["proofs_excluded"], 0)
                self.assertEqual(report["summary"]["checks"], 3)
                self.assertEqual(report["findings"], [])
                self.assertNotIn("secretReading458", render(report, "json"))

    def test_explicit_extension_declarations_remain_outside_checks(self):
        text = """#guard true
lemma bounce (n : Nat) : n = n := by sorry
#guard true
fact stop : True := by sorry
#guard_msg_kind trace in #check true
#guard_msg_kind == false
#guard_infos
"""
        report = assess({"Example.lean": text})
        self.assertEqual(report["summary"]["checks"], 4)
        self.assertEqual(report["files"][0]["proof_ranges"], [[2, 2], [4, 4]])
        self.assertEqual(report["findings"], [])

    @unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
    def test_compact_wrappers_and_identifiers_follow_lean(self):
        source = assess({"Menu.lean": COMPACT})
        trusted = evaluate(COMPACT)
        for report in (source, trusted):
            self.assertEqual(report["summary"]["checks"], 2)
            self.assertEqual(report["summary"]["program_lines"], 1)
            self.assertEqual(report["summary"]["units"], 1)
            for form in ("json", "html", "markdown", "text", "sarif"):
                self.assertNotIn("privateMenu670", render(report, form))
        self.assertEqual(source["findings"], [])
        self.assertEqual(failures(trusted), [(4, 3)])

    @unittest.skipUnless(shutil.which("lean"), "Lean 4.38.0-rc2 is optional")
    def test_changed_multiline_operands_cannot_pass_as_retained_errors(self):
        text = """/-- Accept seven. -/
def constant (x : Nat) : Bool := x == 7
#guard
  constant (let privateInput348 : Nat := 6; privateInput348)
"""
        before = evaluate(text)
        after = evaluate(text.replace(":= 6", ":= 5"), before)
        for r in (before, after):
            self.assertEqual(r["summary"]["units"], 1)
            self.assertEqual(failures(r), [(3, 1)])
            self.assertEqual(r["summary"]["findings"], 1)
            self.assertFalse(gate(r, fail_on="error")["passed"])
            self.assertNotIn("privateInput348", render(r, "json"))
        self.assertEqual(after["comparison"]["new"], 1)
        self.assertEqual(after["comparison"]["retained"], 0)
        self.assertEqual(after["comparison"]["resolved"], 1)

"""Lean goal assignments determine which parts of a tactic supply program values."""

import shutil
import unittest

from lean_assess.scoring import gate

from .test_parameter_usage import trusted

READING = """structure Reading where
  checked : True
  value : Nat
  reviewed : True
"""

STEPS = (
    READING
    + """
def delayed : Reading := ⟨?valid, ?count, ?fresh⟩
where finally
  case fresh => exact trivial
  case count => exact sorry
  case valid => exact trivial

def localResult : Reading := by
  refine ⟨?valid, ?count, ?fresh⟩
  case count => exact sorry
  case valid => exact trivial
  case fresh => exact trivial

def ordered : Reading := by
  refine ⟨?_, ?_, ?_⟩
  · exact trivial
  · exact sorry
  · exact trivial

def cleanup (release : Nat → IO Unit) : IO Reading := do
  try
    return ⟨?valid, ?count, ?fresh⟩
  finally
    release sorry
where finally
  case valid => exact trivial
  case fresh => exact trivial
  case count => exact sorry
"""
)


def errors(report: dict) -> list[tuple[str, int, int]]:
    return [
        (row["rule"], row["line"], row["column"])
        for row in report["findings"]
        if row["severity"] == "error"
    ]


@unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
class GoalSelection(unittest.TestCase):
    def test_proof_first_named_goals_bullets_and_cleanup(self):
        expected = [
            ("COR001", n, line.index("sorry") + 1)
            for n, line in enumerate(STEPS.splitlines(), 1)
            if "sorry" in line
        ]
        self.assertEqual(len(expected), 5)
        first = trusted(STEPS)
        self.assertEqual(errors(first), expected)
        self.assertFalse(gate(first, fail_on="error")["passed"])
        edited = STEPS.replace("exact trivial", "have proofSeal : True := trivial; exact sorry")
        second = trusted(edited, first)
        self.assertEqual(errors(second), expected)
        self.assertNotIn("proofSeal", str(second))
        self.assertEqual(first["score"], second["score"])
        self.assertEqual(first["summary"]["program_lines"], second["summary"]["program_lines"])
        self.assertEqual(second["comparison"]["new"], 0)
        self.assertEqual(second["comparison"]["resolved"], 0)
        self.assertTrue(gate(second, fail_on="error")["passed"])
        self.assertEqual(second["files"][0]["compiler"]["unclassified"], 0)

    def test_shared_steps_keep_values_and_still_hide_nested_proofs(self):
        text = (
            READING
            + """
def wrap {α : Sort _} (_h : True) (x : α) : α := x
def shared : Reading := by
  refine ⟨?_, ?_, ?_⟩
  all_goals exact wrap (by have proofSeal : True := trivial; exact sorry) sorry
def chain : Reading := by
  refine ⟨?_, ?_, ?_⟩ <;> exact sorry
def deferred : Reading := ⟨?p, ?d, ?q⟩
where finally all_goals exact (by exact sorry)
def nested : Reading := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine wrap ?_ ?_
    · exact sorry
    · exact sorry
def rotated : Reading := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  exact sorry
  exact sorry
  exact sorry
"""
        )
        report = trusted(text)
        lines = text.splitlines()
        expected = [("COR001", n, lines[n - 1].rindex("sorry") + 1) for n in (9, 11, 13, 19, 23)]
        self.assertEqual(errors(report), expected)
        self.assertNotIn("proofSeal", str(report))

    def test_failed_cases_are_attributed_to_their_actual_targets(self):
        report = trusted(
            READING
            + """
def postponed : Reading := ⟨?checked, ?value, trivial⟩
where finally
  case checked => exact privateEvidence
  case value => exact missingInput
def inBody : Reading := by
  refine ⟨?checked, ?value, trivial⟩
  case value => exact missingInput
  case checked => exact privateEvidence
"""
        )
        self.assertEqual(errors(report), [("COR006", 9, 23), ("COR006", 12, 23)])
        self.assertNotIn("privateEvidence", str(report))
        self.assertIn("missingInput", str(report))

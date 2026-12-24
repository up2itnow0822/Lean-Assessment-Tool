"""A suppressed message must not change the role of the skipped arguments."""

import shutil
import unittest

from lean_assess.compiler import elaborate
from lean_assess.model import Source
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source

QUIET = """theorem proofTag : True := trivial
#guard_msgs (drop warning) in
def quiet (check : Nat → True → IO Unit) : IO Nat := do
  return 7
  check sorry proofTag
  check sorry sorry
  return sorry

#guard_msgs (drop warning) in
def guardLoop (check : True → IO Unit) : IO Nat := do
  for i in [:3] do
    if i > 1 then
      break
      check sorry
    continue
    check sorry
  return sorry

#guard_msgs (drop warning) in
def readLine (check : True → IO Unit) : IO String := do
  return ← (← IO.getStdin).getLine
  check sorry
  return sorry

#guard_msgs (drop warning) in
def later (check : True → IO Unit) : IO Nat := do
  if (← pure true) then return 0 else return 1
  check sorry
  return sorry
"""
SITES = [
    ("quiet", 5, 9),
    ("quiet", 6, 9),
    ("quiet", 7, 10),
    ("guardLoop", 17, 10),
    ("readLine", 23, 10),
    ("later", 29, 10),
]

MACROS = """import Lean
macro "goHome" : doElem => `(doElem| return 1)
macro "maybeHome" : doElem => `(doElem| if false then return 1)
macro "keepGoing" : doElem => `(doElem| let _ : IO Nat := do return 1)
#guard_msgs (drop warning) in
def early (check : True → IO Unit) : IO Nat := do
  goHome
  check sorry
  return 2
def maybeLate (check : True → IO Unit) : IO Nat := do
  maybeHome
  check sorry
  return 2
def late (check : True → IO Unit) : IO Nat := do
  keepGoing
  check sorry
  return 2
"""


class SuppressedDiagnostics(unittest.TestCase):
    def check_quiet(self, read):
        original = read(QUIET)
        revision = QUIET.replace(" proofTag", " revisedTag", 1).replace(" proofTag", " trivial")
        revision = revision.replace("check sorry sorry", "check sorry trivial")
        revision = revision.replace("check sorry\n", "check (by trivial)\n")
        edited = read(revision, original)
        for report in [original, edited]:
            self.assertEqual(coordinates(report), SITES)
            self.assertFalse(any(d["rule"] in {"COR006", "COR007"} for d in report["findings"]))
            for form in ("text", "markdown", "html", "sarif", "json"):
                rendered = render(report, form)
                for label in ("proofTag", "revisedTag"):
                    self.assertNotIn(label, rendered)
        self.assertEqual(original["score"], edited["score"])
        self.assertEqual(edited["comparison"]["retained"], len(original["findings"]))
        self.assertTrue(gate(edited, fail_on="error")["passed"])
        check_examples_grid(self, read, [("jumps", 553, 210)])

    def test_source(self):
        self.check_quiet(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_quiet(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_jump_inside_a_macro_can_leave_a_live_continuation(self):
        semantic = elaborate(Source("Jumps.lean", MACROS))
        self.assertFalse(any(m["severity"] == "error" for m in semantic.messages))
        start = MACROS.index("check sorry")
        self.assertEqual(
            semantic.skipped_actions, [(start, start + len("check sorry\n  return 2"))]
        )

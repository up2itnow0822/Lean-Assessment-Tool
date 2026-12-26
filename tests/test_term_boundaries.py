"""Leading and trailing term parsers and executable actions after a check."""

import json
import shutil
import subprocess
import unittest
from pathlib import Path

from lean_assess.lexer import lex
from lean_assess.model import Source
from lean_assess.recursive_layout import term_break
from tests.test_assertions import evaluate
from tests.test_callback_boundaries import check_examples_grid
from tests.test_callback_sites import coordinates
from tests.test_recursive_blocks import source

ORACLE = Path(__file__).resolve().parents[1] / "tools" / "TermSymbols.lean"
CASES = [("starters", 304, 304)]
SKIPPED = """/-- Leave several actions unfinished. -/
def many (check : Nat → True → IO Unit) : IO Nat := do
  return 1
  check sorry sorry
  check sorry sorry
  check sorry sorry
  return sorry
/-- The final else branch should still elaborate. -/
def later (ok : Bool) (check : True → IO Unit) : IO Nat := do
  if ok then
    return 0
    check sorry
    check sorry
    return sorry
  else
    let check (n : Nat) := IO.println n
    check sorry
    return sorry
/-- Keep a checked result before and after early exit. -/
def early (check : Nat → True → IO Unit) : IO Nat := do
  check sorry sorry
  return sorry
  check sorry sorry
  return sorry
/-- A skipped call can use a tactic to supply its data. -/
def skipped (check : Nat → True → IO Unit) : IO Nat := do
  return 1
  check (by exact sorry) (by exact sorry)
  return 2
/-- Run the alternative when the first branch is closed. -/
def alternative (ok : Bool) (check : True → IO Unit) : IO Nat := do
  if ok then
    return 0
    check sorry
    return sorry
  else
    check sorry
    return sorry
/-- The final action uses its own value. -/
def braced (check : Nat → True → IO Unit) : IO Nat := do {
  return 1; check sorry sorry; check sorry sorry; return sorry
}
/-- Restore a local value after the nested do expression. -/
def boundary (check : True → IO Unit) : IO Nat := do
  let n ← do
    return 1
    check sorry
    check sorry
    return sorry
  let check (n : Nat) := IO.println n
  check sorry
  return n
"""
EXPECTED = [
    ("many", 4, 9),
    ("many", 5, 9),
    ("many", 6, 9),
    ("many", 7, 10),
    ("later", 14, 12),
    ("later", 17, 11),
    ("later", 18, 12),
    ("early", 21, 9),
    ("early", 22, 10),
    ("early", 23, 9),
    ("early", 24, 10),
    ("skipped", 28, 19),
    ("alternative", 35, 12),
    ("alternative", 38, 12),
    ("braced", 41, 19),
    ("braced", 41, 38),
    ("braced", 41, 58),
    ("boundary", 49, 12),
    ("boundary", 51, 9),
]


def starts_term(symbol: str) -> bool:
    """A complete number precedes the line break. Whitespace matters."""
    tokens = lex(Source("Term.lean", "1\n" + symbol + " x")).tokens
    return term_break(tokens, 1)


class TermBoundaries(unittest.TestCase):
    def test_adjacent_tokens(self):
        for start in ("λ", "Σ", "Σ'", "~~~", "↑", "⇑", "↥", ".some", ".none", "‹", "%[", "*..."):
            self.assertTrue(starts_term(start), start)
        for continuation in ("%", "% [", "*", "* ..", ".{", "<->", "matches", "|||"):
            self.assertFalse(starts_term(continuation), continuation)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_standard_grammar(self):
        first, following = map(
            set,
            json.loads(subprocess.check_output(["lean", "--run", str(ORACLE)], timeout=60)),
        )
        self.assertEqual((len(first), len(following)), (165, 89))
        self.assertEqual(first & following, {"-", "$", ".", "@", "["})
        # At the start of an indented line after a number, '-' subtracts
        # and '$' pipes. Quoted syntax has its own grammar.
        for symbol in sorted(first | following):
            self.assertEqual(starts_term(symbol), symbol in first - {"-", "$"}, symbol)

    def check_skipped(self, read):
        report = read(SKIPPED)
        self.assertEqual(coordinates(report), EXPECTED)
        warnings = [r["line"] for r in report["findings"] if r["rule"] == "COR007"]
        self.assertEqual(warnings, [4, 12, 23, 28, 34, 41, 47] if read is evaluate else [])
        self.assertFalse(any(r["rule"] == "COR006" for r in report["findings"]))
        self.assertEqual(report["summary"]["uncertain_regions"], 0)

    def test_source(self):
        self.check_skipped(source)
        check_examples_grid(self, source, CASES)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_lean(self):
        self.check_skipped(evaluate)
        check_examples_grid(self, evaluate, CASES)

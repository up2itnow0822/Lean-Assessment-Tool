"""Source-only fallback when local proof names overlap with executable code."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_recursive_groups import holes, tokens

PRELUDE = """/-- Keep the value. -/
def hold (n : Nat) (_p : True) : Nat := n
"""

CALLBACKS = (
    PRELUDE
    + """/-- Explicit callback in a later member. -/
def first (transform : Nat → Nat) : Nat :=
  let rec memo : True := trivial,
          applyTo (memo : Nat → Nat) : Nat := (memo sorry)
  hold (applyTo transform) memo
/-- Implicit callback in an earlier member. -/
def last (transform : Nat → Nat) : Nat :=
  let rec applyTo {«memo» : Nat → Nat} := (memo sorry),
          memo : True := trivial
  hold (applyTo (memo := transform)) memo
/-- A lambda captures a callback over several lines. -/
def deferred (transform : Nat → Nat) : Nat :=
  let rec memo : True := trivial
  let query := fun (memo : Nat → Nat) =>
    let n := 0; n + (memo sorry)
  hold (query transform) memo
/-- The binding stops at the next alternative. -/
def unbox (op : Option (Nat → Nat)) : Nat :=
  let rec memo : True := trivial
  match op with
  | some memo => (memo sorry)
  | none => hold sorry memo
/-- The binder is introduced by a tactic. -/
def callback (transform : Nat → Nat) : Nat :=
  let rec memo : True := trivial,
          query : (Nat → Nat) → Nat := by intro memo; exact (memo sorry)
  hold (query transform) memo
/-- A tactic builds the result of a data equation. -/
def compute (x : Nat) : Nat :=
  let rec loop : Nat → Nat
    | 0 => by sorry
    | k+1 => loop k,
    memo : True := trivial
  hold (loop x) memo
"""
)

# Only change declarations and uses of the proof, leaving every binder,
# named argument label and executable reference exactly as it was.
RENAMED = CALLBACKS.replace("memo : True", "secretProof : True").replace(
    " memo\n", " secretProof\n"
)

LAYOUT = (
    PRELUDE
    + """/-- Continuation after an inline let. -/
def direct : Nat := let rec secretProof : True :=
    sorry
  hold sorry secretProof
/-- An equation with two patterns. -/
def paired : Nat := let rec secretProof : Nat → Nat → True
    | 0, _ => sorry
    | n+1, j => secretProof n j
  hold sorry (secretProof 1 2)
/-- Wrapped branches that contain another let. -/
def nested : Nat := let rec secretProof (n : Nat) : True := match n with
    | 0 => let _x : Nat := sorry; sorry
    | _ => trivial;
  hold sorry (secretProof 2)
/-- A nested lambda. -/
def wrapped : Nat := let rec secretProof : Nat → True := fun _ =>
    sorry
  hold sorry (secretProof 1)
/-- The second semicolon introduces the continuation. -/
def sequence : Nat :=
  let rec secretProof : True := let _n : Nat := sorry; sorry;
  hold sorry secretProof
/-- There is a separate program in a do block. -/
def result : Nat := Id.run do
  let rec secretProof : True := by
    have _t : True := sorry
    trivial
  return hold sorry secretProof
"""
)


def review(code, previous=None):
    return assess({"App.lean": code}, baseline=previous)


class LocalScope(unittest.TestCase):
    def check_callbacks(self, read):
        first = read(CALLBACKS)
        second = read(RENAMED, first)
        for report in (first, second):
            self.assertEqual(
                holes(report),
                [
                    (6, "first"),
                    (10, "last"),
                    (17, "deferred"),
                    (23, "unbox"),
                    (24, "unbox"),
                    (28, "callback"),
                    (33, "compute"),
                ],
            )
            self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
            self.assertNotIn("secretProof", render(report, "json"))
        self.assertEqual(first["score"], second["score"])
        self.assertEqual(second["comparison"]["new"], 0)
        self.assertEqual(second["comparison"]["resolved"], 0)
        self.assertTrue(gate(second, fail_on="error")["passed"])

    def check_layout(self, read):
        report = read(LAYOUT)
        self.assertEqual(
            holes(report),
            [
                (6, "direct"),
                (11, "paired"),
                (16, "nested"),
                (20, "wrapped"),
                (24, "sequence"),
                (30, "result"),
            ],
        )
        self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))
        for fmt in ("json", "html", "text", "markdown", "sarif"):
            self.assertNotIn("secretProof", render(report, fmt))

    def test_shadowing_preserves_binders_arguments_and_program_findings(self):
        self.assertEqual(tokens(CALLBACKS), tokens(RENAMED))
        self.check_callbacks(review)

    def test_program_continuation_is_outside_proof(self):
        self.assertNotIn("secretProof", str(tokens(LAYOUT)))
        self.check_layout(review)
        proof_only = LAYOUT.replace("hold sorry", "hold 1")
        self.assertEqual(holes(review(proof_only)), [])

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler_checks_each_layout_and_both_callback_spellings(self):
        self.check_layout(evaluate)
        self.check_callbacks(evaluate)

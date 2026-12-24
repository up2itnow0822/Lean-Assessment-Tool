"""Keep section variables in scope, in order and separate from proof operations."""

from __future__ import annotations

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import errors, exercise
from .test_recursive_blocks import source

SECTIONS = """set_option linter.unusedVariables false
namespace Tally
section
variable {α : Type} [Inhabited α]
def sized (xs : List α) (_h : True) (n : Nat) := xs.length + n
def first (xs : List α) (_h : True) (n : Nat) := xs.headD default
end
section
variable {α : Type} [BEq α] [LawfulBEq α]
def plain (x : α) (_h : True) (n : Nat) := n
def same (x : α) (y : α) (_h : True) (n : Nat) := if x == y then n else 2*n
end
section
variable {α : Type} {β : α → Type}
def flat (v : β i) (ok : True) (n : Nat) := n
end
section
variable {n : Nat} {i : Fin n}
def step (h : i.val < n) (k : Nat) := k
def fits (x : Nat) (h : i.val < x) (n : Nat) := n
end
section
variable {α : Type} [Inhabited α] {m : Nat} [_inst : NeZero m]
def bucket (xs : Vector α m) (ok : True) (n : Nat) := n
end
section
variable {α : Type} {cmp : α → α → Ordering}
def before (x y : α) (p : cmp x y = .lt) (k : Nat) := k
end
section
variable {n : Nat} [NeZero n]
def bound (i : Fin n) (ok : True) (n : Nat) := n
def index (n : Nat) (ok : True) (k : Nat) := k
def implicitBound (n : Nat) [NeZero n] (k : Nat) := k
end
section
variable (n : Nat) (α : Type)
def typed (xs : Vector α n) (ok : True) (k : Nat) := k
def simple (xs : List α) (ok : True) (k : Nat) := k
end
section
variable {α : Type} {n : Nat} [inst : Inhabited α] [Nonempty α] [NeZero n]
def counted (items : Vector α n) (p : True) (k : Nat) := items.size + k
def firstOnly (items : List α) (p : True) (k : Nat) := items.length + k
end
end Tally
def t1 := @Tally.sized Nat % ?p %
def t2 := @Tally.first Nat % % ?p %
def t3 := @Tally.plain Nat % ?p %
def t4 := @Tally.same Nat % % % ?p %
def t5 := @Tally.flat Nat (fun _ => Nat) 0 % ?p %
def t6 := @Tally.step 5 % ?p %
def t7 := @Tally.fits 5 % % ?p %
def t8 := @Tally.bucket Nat 8 % ?p %
def t9 := @Tally.before Nat compare % % ?p %
def t10 := @Tally.bound 5 % ?p %
def t11 := @Tally.index % ?p %
def t12 := @Tally.implicitBound % ?p %
def t13 := @Tally.typed 4 Nat % ?p %
def t14 := @Tally.simple Nat % ?p %
def t15 := @Tally.counted Nat 4 % ?p %
def t16 := @Tally.firstOnly Nat % ?p %
def t17 := Tally.typed 4 Nat % ?p %
def t18 := Tally.simple Nat % ?p %
def t19 := (@Tally.counted Nat) (% : Vector Nat 3) ?p %
def t20 := (@Tally.bucket Nat) (% : Vector Nat 3) ?p %
section
variable {α : Type}
variable (α) in
def asInput (x : α) (h : True) (n : Nat) := n
def afterInput (x : α) (h : True) (n : Nat) := n
variable (α) in
set_option pp.universes true in
def innerInput (x : α) (h : True) (n : Nat) := n
def afterInner (x : α) (h : True) (n : Nat) := n
end
section
variable (n : Nat)
def includeBody (x : Nat) (h : True) (k : Nat) := n + k + x
def shadowBody (x : Nat) (h : True) (k : Nat) := let n := x; n + k
def localInput (n : Nat) (h : True) (k : Nat) := n + k
end
section
variable {α : Type} [Inhabited α]
def skip (xs : List α) (ok : True) (n : Nat) :=
  have _: True := by let _ : Nat := default; trivial
  n + xs.length
def skipTwo (xs : List α) (ok : True) (n : Nat) :=
  have _: True := by trivial
  n + xs.length
end
def use1 := asInput Nat % ?p %
def use2 := afterInput (% : Nat) ?p %
def use3 := innerInput Nat % ?p %
def use4 := afterInner (% : Nat) ?p %
def use5 := includeBody % % ?p %
def use6 := shadowBody % ?p %
def use7 := localInput % ?p %
def use8 := @skip Nat % ?p %
def use9 := @skipTwo Nat % ?p %
section
variable (α : Type)
variable {α}
def flipped (x : α) (h : True) (n : Nat) := n
section
variable (α)
def forced (x : α) (h : True) (n : Nat) := n
end
def flippedAgain (x : α) (h : True) (n : Nat) := n
end
section
variable [Monad m]
def visit (x : Nat) (p : True) (z : Nat) : m Nat := pure (x + z)
end
def a1 := flipped (% : String) ?p %
def a2 := forced Bool % ?p %
def a3 := flippedAgain (% : Nat) ?p %
def a4 : Id Nat := (@visit Id) % ?p %
def a5 : Id Nat := @visit Id % % ?p %
"""

STRUCTURES = """set_option linter.unusedVariables false
namespace Headers
structure Item (α : Type) [Inhabited α] where
  value : α
structure Registry (α : Type) (β : Type) [BEq α] [Hashable α] where
  entries : List (α × β)
structure Other (α : Type) (β : Type) [BEq β] where
  entries : List (α × β)
end Headers

namespace UseHeaders
open Headers
section
variable {α : Type} [Inhabited α]
def readKey (x : Item α) (h : True) (key : Nat) := key
def returnKey (n : Nat) (h : True) (x : α) : Item α := ⟨x⟩
def nested (xs : Array (Item α)) (h : True) (index : Nat) := xs.size + index
def plain (xs : Array α) (h : True) (index : Nat) := xs.size + index
end
section
variable {α β : Type}
variable {_ : BEq α} {_ : Hashable α}
def collect (x : Headers.Registry α β) (h : True) (key : Nat) := key
def collect2 (x : Registry α β) (h : True) (key : Nat) := key
def normal (x : List α) (y : β) (h : True) (key : Nat) := key
end
section
variable {α β : Type} [BEq β] [Inhabited α]
def takeOther (x : Headers.Other α β) (h : True) (key : Nat) := key
end
section
variable {α β : Type} [BEq β] [Inhabited α]
def concrete (x : Other α Nat) (n : β) (h : True) (key : Nat) := key
end
end UseHeaders

open UseHeaders
def take1 := @readKey Nat % % ?p %
def take2 := @returnKey Nat % % ?p %
def take3 := @nested Nat % % ?p %
def take4 := @plain Nat % ?p %
def take5 := @collect Nat Bool % % % ?p %
def take6 := @collect2 Nat Bool % % % ?p %
def take7 := @normal Nat Bool % % ?p %
def take8 := @takeOther Nat Bool % % ?p %
def take9 := @concrete Nat Bool % % ?p %
"""


class SectionArguments(unittest.TestCase):
    def check_variables(self, read):
        baseline = None
        for proof in ("sorry", "(let proofMarker : Nat := 0; sorry)"):
            code, expected = exercise(SECTIONS + STRUCTURES, proof)
            self.assertEqual(len(expected), 103)
            report = read(code, baseline)
            self.assertEqual(errors(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertNotIn("proofMarker", json.dumps(report))
            self.assertEqual(gate(report, fail_on="error")["passed"], baseline is not None)
            if baseline:
                self.assertEqual(report["score"], baseline["score"])
                self.assertEqual(report["comparison"]["retained"], len(baseline["findings"]))
            baseline = report

    def test_variables(self):
        self.check_variables(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler(self):
        self.check_variables(evaluate)

    def test_required_instance_across_import(self):
        declarations, calls = STRUCTURES.split("namespace UseHeaders", 1)
        imported = "import Header\nnamespace UseHeaders" + calls
        for proof in ("sorry", "(let proofMarker : Nat := 0; sorry)"):
            code, expected = exercise(imported, proof)
            report = assess({"Header.lean": declarations, "Consumer.lean": code})
            self.assertEqual(len(expected), 28)
            self.assertEqual(errors(report), expected)
            self.assertNotIn("proofMarker", json.dumps(report))

    def test_partial_editor_input(self):
        for row in ("variable (α) in", "variable [Inhabited α] in", "variable {β : Type} in"):
            with self.subTest(row=row):
                incomplete = "section\nvariable {α : Type}\n" + row + "\nend\n"
                report = source(incomplete + "def live : Nat := sorry\n")
                self.assertIn((5, 19), errors(report))

    def test_long_widths_stop_before_the_next_definition(self):
        long_term = "0#" * 4096 + "8"
        code = f"def editing := {long_term}\ndef live : Nat := sorry\n"
        self.assertEqual(errors(source(code)), [(2, 19)])

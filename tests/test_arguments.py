"""New operating cases. Hold data fixed while varying proof implementations."""

from __future__ import annotations

import shutil
import subprocess
import unittest

from .test_projection import report
from .test_semantics import trusted

PREDICATES = """example (P : (Nat → Nat) → Prop) : P (fun x => x) := by sorry
example (P : Nat → Prop) : P 1 := by sorry
example (P Q : Nat → Prop) : Q 0 := sorry
example (P : Nat → Type) : P 0 := sorry
example (f : (Nat → Prop) → Nat) : Nat := sorry
section
variable {α : Type} (Good : α → Prop) (a : α)
def witness : Good a := by sorry
end
def data : ∀ (P : Nat → Prop), (n : Nat) → Nat := by sorry
def test : ∀ (P : Nat → Prop), P 1 := by sorry
def pass : (P : Nat → Prop) → P 1 := by sorry
def predicate (n : Nat) : Prop := n = n
def prove : predicate 1 := by sorry
def passType (P : Type) : P := sorry
"""

CONSTRUCTORS = """def one : Fin 3 := @Fin.mk 3 sorry (by sorry)
def two : Fin 3 := Fin.mk (n := 3) sorry (by sorry)
def a : Fin 3 := @Fin.mk 3 2 sorry
def b : Fin 3 := Fin.mk (n := 3) 2 sorry
def three : {x : Nat // x < 3} := @Subtype.mk Nat (fun x => x < 3) sorry (by sorry)
def lane (priority : Bool) : Fin 3 :=
  @Fin.mk 3 (if priority then 1 else 2) (by split <;> decide)
def slot (enabled : Bool) : Fin 3 :=
  Fin.mk (n := 3) (if enabled then 1 else 1) (by simp)
def opt : Option (Fin 2) := some ⟨by exact sorry, by sorry⟩
def keep (x : Bool) : Option (Fin 3) := if x then some ⟨1, sorry⟩ else none
def more : Option Nat := some (by exact sorry)
"""

RECORDS = """structure Interval where
  left : Nat
  right : Nat
  ordered : left ≤ right
def zero : Interval := { left := 1, right := 2, ordered := sorry }
def one : Interval where
  left := 1
  right := 2
  ordered := sorry
def two : Interval := ⟨1, 2, sorry⟩
def three : Interval := Interval.mk 1 2 (sorry)
def missing : Interval := { left := by exact sorry, right := 2, ordered := by sorry }
structure JobCount where
  count : Nat := by exact sorry
  valid : count = count := sorry
def initial : JobCount := {}
"""

GETTERS = """def a (o : Option Nat) : Nat := o.get sorry
def b (o : Option Nat) : Nat := Option.get o sorry
def c (xs : List Nat) : Nat := xs.head sorry
def d (xs : List Nat) : Nat := xs.getLast sorry
def e (xs : List Nat) : Nat := List.head xs sorry
def f (xs : List Nat) : Nat := xs.get sorry
def g (xs : List Nat) : Nat := List.get xs sorry
def h (o : Option Nat) : Nat := Option.get (α := Nat) o sorry
def i (xs : List Nat) : Nat := List.head (α := Nat) xs sorry
def j (xs : List Nat) : Nat := List.getLast (α := Nat) xs sorry
def k : Nat := Option.get (α := Nat) sorry (by sorry)
def l : Nat := List.head (α := Nat) sorry (by sorry)
def m : Nat := @List.head Nat sorry (by sorry)
def read? (enabled : Bool) : Option (Fin 3) := do
  guard enabled
  return ⟨1, sorry⟩
def bad? (enabled : Bool) : Option (Fin 3) := do
  guard enabled
  return ⟨by exact sorry, by sorry⟩
"""


INDEX = """structure Pixels where
  data : Array Nat

instance : GetElem Pixels Nat Nat fun p i => i < p.data.size where
  getElem p i h := p.data[i]

structure Other where
  data : Array Nat

instance : GetElem Other Nat Nat fun p i => i < p.data.size where
  getElem _ _ _ := sorry

def conditional (i n : Nat) : if i < n then Nat else Nat := by
  split <;> exact sorry

def same : (1 < 3) → True := by sorry
def bounded : 1 < 3 := sorry
def yes (i n : Nat) : if i < n then (i < n) else (n ≤ i) := by sorry
def no (i n : Nat) : if i = n then Nat else UInt8 := sorry
"""


VARIANTS = """def bound (n : Nat) : (match n with | 0 => n = 0 | _ => 0 < n) := by sorry
def bound2 (n : Nat) : match n with | 0 => n = 0 | _ => 0 < n := by sorry
def data (n : Nat) : (match n with | 0 => Nat | _ => UInt8) := by sorry
def tag (n : Nat) : match n with | 0 => Nat | _ => UInt8 := sorry
def flags (n : Nat) : (match n with | 0 | 1 => True | _ => False) := sorry
def branch (n : Nat) : (match n with | 0 => True | _ => if n < 3 then True else False) := sorry
def slot (capacity : Nat) : if capacity < 8 then Fin 2 else Fin 3 := by
  split
  · exact ⟨0, sorry⟩
  · exact ⟨1, sorry⟩
def missing (capacity : Nat) : if capacity < 8 then Fin 2 else Fin 3 := by
  split
  · exact ⟨by exact sorry, by sorry⟩
  · exact ⟨1, by decide⟩
"""


def holes(r: dict) -> list[int]:
    return [d["line"] for d in r["findings"] if d["rule"] == "COR001"]


class ArgumentTests(unittest.TestCase):
    def assert_roles(self, review):
        variants = review(VARIANTS)
        self.assertEqual(holes(variants), [3, 4, 13])
        self.assertEqual(variants["summary"]["proofs_excluded"], 4)
        self.assertNotIn("COR006", [d["rule"] for d in variants["findings"]])
        indices = review(INDEX)
        self.assertEqual(holes(indices), [11, 14, 19])
        self.assertEqual(indices["summary"]["proofs_excluded"], 3)
        self.assertNotIn("COR006", [d["rule"] for d in indices["findings"]])
        r = review(PREDICATES)
        self.assertEqual(holes(r), [4, 5, 10, 15])
        self.assertEqual(r["summary"]["proofs_excluded"], 7)
        r = review(CONSTRUCTORS)
        self.assertEqual(holes(r), [1, 2, 5, 10, 12])
        codes = [d["rule"] for d in r["findings"]]
        self.assertIn("CON005", codes)
        self.assertNotIn("CLR006", codes)
        self.assertNotIn("COR006", codes)
        getters = review(GETTERS)
        self.assertEqual(holes(getters), [6, 7, 11, 12, 13, 19])
        self.assertNotIn("COR006", [d["rule"] for d in getters["findings"]])

    def test_static(self):
        self.assert_roles(report)
        self.assertEqual(holes(report(RECORDS)), [12, 14])

    @unittest.skipUnless(shutil.which("lean"), "Lean provides typed position evidence")
    def test_compiler(self):
        self.assert_roles(trusted)
        # The tactic in JobCount.count is also run at the use site on line 16.
        result = trusted(RECORDS)
        self.assertEqual(holes(result), [12, 14, 16])
        self.assertEqual(
            [(f["line"], f["evidence"]) for f in result["findings"] if f["rule"] == "COR001"],
            [(12, "source"), (14, "source"), (16, "compiler")],
        )

    @unittest.skipUnless(shutil.which("lean"), "Lean provides the expanded record")
    def test_default_at_use_distinguishes_data_and_proof_fields(self):
        for count, proof, value, expanded, expected in (
            ("sorry", "sorry", "{ count := 4 }", "4", [2]),
            ("sorry", "sorry", "{}", "sorry", [2, 4]),
            ("sorry", "by rfl", "{}", "sorry", [2, 4]),
            ("4", "sorry", "{}", "4", []),
        ):
            code = f"""structure JobCount where
  count : Nat := by exact {count}
  valid : count = count := {proof}
def initial : JobCount := {value}
"""
            with self.subTest(count=count, proof=proof, value=value):
                run = subprocess.run(
                    ["lean", "--stdin"],
                    input=code + "#print initial\n",
                    capture_output=True,
                    text=True,
                    timeout=60,
                )
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertIn("def initial", run.stdout)
                self.assertIn(f"count := {expanded}", run.stdout.split("def initial")[-1])
                self.assertEqual(holes(report(code)), [2] if count == "sorry" else [])
                assessed = trusted(code)
                self.assertEqual(holes(assessed), expected)
                self.assertNotIn("COR006", [d["rule"] for d in assessed["findings"]])

    def test_section_shadowing_and_ungrouped_binders(self):
        code = """section
variable (P : Nat → Prop)
def a : P 1 := sorry
def b (P : Type) : P := sorry
def c : ∀ P : Nat → Prop, P 1 := sorry
end
def d (P : Nat → Type) : P 2 := sorry
"""
        self.assertEqual(holes(report(code)), [4, 7])

    def test_help_uses_keywords(self):
        r = report("#help command def\n#help command theorem\ndef f : Nat := sorry")
        self.assertEqual(r["summary"]["units"], 1)
        self.assertEqual(holes(r), [3])

    def test_proof_edits_keep_every_dimension_and_fingerprint(self):
        base = RECORDS.split("def missing")[0]
        clean = report(base)
        for proof in ["by decide", "(if True then by decide else by decide)", "(by decide:1 ≤ 2)"]:
            other = report(base.replace("sorry", proof))
            self.assertEqual(clean["score"], other["score"])
            self.assertEqual(
                [d["fingerprint"] for d in clean["findings"]],
                [d["fingerprint"] for d in other["findings"]],
            )

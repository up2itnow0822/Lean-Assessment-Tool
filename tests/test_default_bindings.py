"""Default expressions have their own environment even when later names repeat."""

import shutil
import unittest

from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import assert_inputs, errors
from .test_operations import op_rows
from .test_recursive_blocks import source

ROLES = """import Std.Data.HashMap.Basic
structure Scale where
  factor : Nat
def Scale.get (m : Scale) (x y : Nat) : Nat := m.factor * x + y
def count (m : Scale) (n : Nat := m.get 2 %)
    (m : Std.HashMap Nat Nat := ∅) : Nat := n + m.size
def lookup (m : Std.HashMap Nat Nat) (n : Nat := m.get 3 ?p)
    (m : Scale := ⟨4⟩) : Nat := n + m.factor
def choose (get : Nat → True → Nat) (n : Nat := get 4 ?p) := n
def also (get : Nat → True → Nat) (n : Nat := get % ?p) := n
def live (get : Nat → True → Nat) (n : Nat := get 4 True.intro) := get n ?p
def both (read : Nat → Nat → Nat) (n : Nat := read % %) := n
def nested (get : Nat → True → Nat) (n := let x := 4; get x ?p) := n
def dependent (f : (n : Nat) → n = n → Nat) (n := f % ?p) := n
"""

READS = """structure Parcel where
  head! : Nat
def before (xs : List Nat) (n : Nat := xs.head!) (xs : Parcel := ⟨3⟩) := n + xs.head!
def after (xs : Parcel) (n : Nat := xs.head!) (xs : List Nat := [4]) := n + xs.head!
#guard before [2] == 5
#guard after ⟨2⟩ == 6
"""

CALLBACK = """/-- Supply a sample count. -/
def choose (get : Nat → True → Nat) (n : Nat := get 4 True.intro) : Nat := n
"""

ORIGINAL = """import Std.Data.HashMap.Basic
/-- A numeric scale. -/
structure Scale where
  factor : Nat
/-- Multiply and offset. -/
def Scale.get (m : Scale) (x y : Nat) : Nat := m.factor * x + y
/-- Pick a default using the numeric scale. -/
def read (m : Scale) (n : Nat := m.get 2 sorry)
    (later : Std.HashMap Nat Nat := ∅) : Nat := n + later.size
"""


class DefaultBindings(unittest.TestCase):
    def check_cases(self, read):
        assert_inputs(self, read, ROLES, 5, 6)
        fields = read(READS)
        self.assertEqual(fields["summary"]["checks"], 2)
        self.assertEqual(errors(fields), [])
        self.assertCountEqual(
            [(f["rule"], f["line"], f["column"]) for f in op_rows(fields)],
            [
                ("COR003", 3, READS.splitlines()[2].index("xs.head!") + 1),
                ("COR003", 4, READS.splitlines()[3].rindex("xs.head!") + 1),
            ],
        )
        before = read(CALLBACK)
        after = read(CALLBACK.replace("True.intro", "sorry"), before)
        self.assertEqual(before["score"]["overall"], 100)
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(after["comparison"]["new"], 0)
        self.assertTrue(gate(after, fail_on="error")["passed"])
        for text in [ORIGINAL, ORIGINAL.replace("later", "m")]:
            out = read(text)
            self.assertEqual(errors(out), [(8, 42)])
            self.assertFalse(gate(out, fail_on="error")["passed"])

    def test_syntax(self):
        self.check_cases(source)

    def test_typed_result_and_inferred_default(self):
        # Defaults also occur in an arrow or forall return type. A tactic
        # without a declared goal lacks enough evidence for a data finding.
        result = source("def count : (_ : Nat := by exact sorry) → Nat := fun n => n\n")
        self.assertEqual(errors(result), [(1, 34)])
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        unknown = source("def unknown (h := by sorry) := (fun _ : True => 1) h\n")
        self.assertEqual(unknown["summary"]["uncertain_regions"], 1)
        self.assertEqual(errors(unknown), [])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_cases(evaluate)


AUTO = """def choose (n := by sorry) := Nat.succ n
def check (h := by sorry) := (fun _ : True => 1) h
def gate (n : Nat := by sorry) := Nat.succ n
def proof (h : True := by sorry) := (fun _ : True => 1) h
def chooseValue (n := 2) := Nat.succ n
def test (h := by decide) := (fun _ : True => 1) h
#guard test == 1
#guard chooseValue == 3
"""


class DeferredDefaults(unittest.TestCase):
    def test_deferred_uncertainty(self):
        report = source(AUTO)
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 3)
        self.assertEqual(errors(report), [(3, 25)])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_resolved_auto_params(self):
        report = evaluate(AUTO)
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(errors(report), [(1, 21), (3, 25)])


INSTANCE = """/-- Compute a value from the given evidence. -/
def sample (p : Prop) [Decidable p] (evidence : p) (f : p → Nat)
    (n : Nat := f evidence) : Nat := n
"""
STOCK = """import Std.Data.HashMap.Lemmas
/-- A stocked item. -/
def stock : Std.HashMap Nat Nat := (∅ : Std.HashMap Nat Nat).insert 3 7
theorem available : 3 ∈ stock := by simp [stock]
/-- Read stock when no count is supplied. -/
def first (n : Nat := by exact Std.HashMap.get stock 3 available) : Nat := n
/-- Use the default at a call site. -/
def selected : Nat := first
"""

MIXED = """import Std.Data.HashMap.Basic
def stock : Std.HashMap Nat Nat := ∅
def read (n : Nat := by exact stock.get % ?p) := n
def read2 (n : Nat := by exact Std.HashMap.get stock % ?p) := n
def fromProof (p : Prop) [Decidable p] (f : p → Nat) (n : Nat := f ?p) := n
def named (p : Prop) [inst : Decidable p] (f : p → Nat) (n : Nat := f ?p) := n
def implied {p} [Decidable p] (f : p → Nat) (n : Nat := f ?p) := n
def earlier (p : Prop) [Decidable p] (h : p := ?p) (f : p → Nat) := f h
def nested (m : Std.HashMap Nat Nat) (f : Nat → True → Nat) (v := f (m.get % ?p) ?p) := v
def nested2 (m : Std.HashMap Nat Nat) (f : Nat → True → Nat) (v := m.get (f % ?p) ?p) := v
"""


class StoredArguments(unittest.TestCase):
    def check(self, read):
        assert_inputs(self, read, MIXED, 4, 10)
        for program, fragment, altered in [
            (INSTANCE, "f evidence", "f sorry"),
            (STOCK, "3 available", "3 sorry"),
        ]:
            before = read(program)
            after = read(program.replace(fragment, altered), before)
            self.assertEqual(errors(before), [])
            self.assertEqual(errors(after), [])
            self.assertEqual(before["score"]["overall"], 100)
            self.assertEqual(before["score"], after["score"])
            self.assertEqual(after["comparison"]["new"], 0)
            self.assertTrue(gate(after, fail_on="error")["passed"])

    def test_without_compiler(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_from_lean(self):
        self.check(evaluate)

"""Original proof exercises, adjacent executable holes and equivalent proof rewrites."""

import json
import shutil
import subprocess
import unittest

from lean_assess.engine import assess

from .notation_cases import (
    ALIASES,
    APPLICATION,
    BINDING_FORMS,
    CHAINS,
    CONTEXT,
    EMBEDDED_NOTATION,
    JUDGMENTS,
    NOTATION,
    OUTER_FORMS,
    PARAMETERIZED,
    PRODUCTS,
    QUANTIFIED,
    QUANTIFIER_FORMS,
    WRAPPERS,
)
from .test_cli import cli

BOOLEANS = """def enabled (n : Nat) : Bool := n == 0
def current : Bool := enabled 0
universe u
def echo (A : Type u) (value : A) : A := value
example : enabled 0 := §
example : !(enabled 1) := §
example : current := §
example : echo Bool true := §
example : @id Bool true := §
example : id (α := Bool) true := §
example : decide True := §
example : (0 == 0) := §
example : (true : Bool) := §
example : (false != true) := §
example (b : Bool) : b → b := §
def compute : Bool := sorry
def choice : Option Bool := sorry
def inferredType : id Bool := sorry
def currentType : echo Type Bool := sorry
"""

BINDINGS = """def permit : Bool := true
example : let vote := true; vote := §
example : let ok : Prop := True; ok := §
example : (let num := 3; num = 3) := §
example :
    let x := 1
    let y : Nat := x + 1
    x < y := §
example : let n := 0
  !(n == 2) := §
example : let permit : Type := Nat; permit := sorry
example : let width := 5; Fin width := sorry
def stored : let result := 2 = 2; Decidable result := sorry
def evaluate : let n := 2; if n == 1 then String else Bool := sorry
def next : permit := §
def dependentPair : Σ' m : Nat, m = 1 := sorry
example : letI := (inferInstance : Inhabited Nat); default (α := Nat) = 0 := §
example : letI := (inferInstance : Inhabited Nat); Nat := sorry
"""

LOCAL = """def Checked (x y n : Nat) : Prop := x + y = n
abbrev Count (x y n : Nat) : Type := Fin (x + y + n + 1)
section
local notation:45 a " ⊨ " b " ∶ " n => Checked a b n
local notation:51 a " ≗ " b " [LIMIT " n "]" => Checked a b n
example : 2 ⊨ 1 ∶ 3 := §
def valid : 2 ≗ 1 [LIMIT 3] := §
end
section
local notation:45 a " ⊨ " b " ∶ " n => Count a b n
local notation:51 a " ≗ " b " [LIMIT " n "]" => Count a b n
example : 2 ⊨ 1 ∶ 3 := sorry
def sequence : 2 ≗ 1 [LIMIT 3] := sorry
end
"""

VARIABLES = """def approved : Bool := true
section
variable (approved : Type) (holds : Nat → Bool)
def outer : approved := sorry
example (h : holds 2) : holds 2 := §
section
variable (copyAt : (T : Type) → T → T)
example (h : copyAt Bool true) : copyAt Bool true := §
end
end
def claim : approved := §
def shadow (approved : Type) : approved := sorry
def dataAt (f : Type → Bool → Type) : f Bool true := sorry
def localEvidence (copyAt : (T : Type) → T → T) : copyAt Bool true := §
"""


TRIPLES = """import Std.WP
open Std WP
def first : Id Nat := pure 1
example : ⦃True⦄ first ⦃fun r => r = 1⦄ := §
example :
    ⦃True⦄
    do
      let x ← first
      pure (x + 1)
    ⦃fun r => r = 2⦄ := §
def actual : Nat := sorry
"""

PRIORITY = """universe u
inductive Link {T : Type u} : T → T → Type u
  | tie {n : T} : Link n n
local infix:50 (priority := high) " = " => Link
def Pairing (T : Type u) := Σ (n : T), ∀ m, n = m
def Row (T : Type u) := ∀ (n m : T), n = m
def first : 0 = 0 := sorry
def second : Pairing Nat := sorry
def third : Row Nat := sorry
example : 2 == 2 := §
"""


REOPEN = """def Aligned (m n : Nat) : Prop := m = n
abbrev Shelf (m n : Nat) : Type := Fin (m + n + 1)
namespace Catalog
scoped infix:50 " ⋈ " => Aligned
example : 1 ⋈ 1 := §
end Catalog
open scoped Catalog in
example : 2 ⋈ 2 := §
section
open Catalog
example : 3 ⋈ 3 := §
end
namespace Sizes
scoped infix:50 (priority := high) " = " => Shelf
example : 1 = 2 := sorry
end Sizes
example : 1 = 1 := §
section
open scoped Sizes
example : 2 = 3 := sorry
end
example : 3 = 3 := §
"""

COMPOUND = """abbrev Shelf (m n : Nat) : Type := Fin (m + n + 1)
def Aligned (m n : Nat) : Prop := m = n
infix:50 " ⋈ " => Aligned
section
local notation:50 (priority := high) a:51 " ⋈ " b:51 => Shelf a b
example : 1 ⋈ 2 := sorry
end
example : 1 ⋈ 1 := §
example : (fun n => n ⋈ n) 2 := §
example : (fun n => Decidable (n ⋈ n)) 2 := sorry
example : (fun n => Fin (n + 1)) 3 := sorry
section
local notation:50 (priority := high) a:51 " = " b:51 => Shelf a b
example : 2 = 3 := sorry
end
section
local infix:50 " |= " => Shelf
example : 2 |= 3 := sorry
end
section
local infix:50 " <=> " => Shelf
example : 1 <=> 4 := sorry
end
section
local notation "size=" a " atRow " b => Shelf a b
example : size=2 atRow 5 := sorry
end
"""


SPECIALIZATIONS = """universe u
def selectAt (tag : Nat) (T : Type u) (value : T) : T := value
def keepAt (n : Nat) {indexed : Bool} (T : Type u) (x : T) : T := x
example : selectAt (tag := 1) Bool true := §
example : selectAt (value := true) 2 Bool := §
example : selectAt (T := Bool) 3 true := §
example : keepAt 2 (indexed := true) Bool true := §
example : @keepAt 2 true Bool true := §
example : @id.{1} (Bool) true := §
example : id (α := (Bool)) true := §
example : @id _root_.Bool true := §
def stored : selectAt (tag := 1) Type Bool := sorry
def label : selectAt (value := Nat) 1 Type := sorry
def keyed : keepAt 3 (indexed := true) Type Bool := sorry
def flag : @keepAt 2 true Type Bool := sorry
def row (choose : Nat → (T : Type 1) → T → T) : choose 1 Type Bool := sorry
example (choose : Nat → (T : Type) → T → T) : choose 1 Bool true := §
"""

SHADOWS = """universe u
namespace Glossary
abbrev Bool := Type
def Row : Bool := Nat
def column : Row := sorry
def data : (Row : Bool) := sorry
def isKnown : _root_.Bool := true
example : isKnown := §
end Glossary
def carryAt (Bool : Type u) (x : Bool) : Bool := x
example : carryAt Bool true := §
def retained : carryAt Type Nat := sorry
def stored : carryAt Type Bool := sorry
def enabled : Bool := true
section
variable (enabled : Type)
def item : enabled := sorry
end
example : enabled := §
"""

LOCAL_VALUES = """def current : let position := 1; Bool := true
example : current := §
example : let valid (x : Nat) : Bool := x == 1; valid 1 := §
example : let same (x : Nat) : Prop := x = x; same 3 := §
example : let box (x : Nat) : Type := Fin x; box 3 := sorry
def label : let ok := let n := 1; n == 1; String := sorry
def size : let ok := let n := 1; n == 1; Fin (if ok then 2 else 1) := sorry
example : let ok := let n := 1; n == 1; ok := §
def tailData : let index := 3; Bool := sorry
"""


def holes(report):
    return [(d["line"], d["column"]) for d in report["findings"] if d["rule"] == "COR001"]


def positions(source):
    return [
        (i, line.index("sorry") + 1)
        for i, line in enumerate(source.splitlines(), start=1)
        if "sorry" in line
    ]


class Coursework(unittest.TestCase):
    def verify_pair(self, source):
        before, after = [
            assess({"Course.lean": source.replace("§", expr)})
            for expr in ("sorry", "by\n  let unused := [1].head!\n  exact sorry")
        ]
        self.assertEqual(holes(before), positions(source))
        self.assertEqual(
            before["summary"]["proofs_excluded"], source.count("§") + source.count(" Prop where")
        )
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(before["summary"], after["summary"])
        self.assertEqual(
            [d["fingerprint"] for d in before["findings"]],
            [d["fingerprint"] for d in after["findings"]],
        )

    def test_bool_value_in_type_position(self):
        self.verify_pair(BOOLEANS)

    def test_named_arguments_before_and_after_result_type(self):
        self.verify_pair(SPECIALIZATIONS)

    def test_shadowed_bool_is_not_the_standard_type(self):
        self.verify_pair(SHADOWS)

    def test_local_functions_inner_assignments_and_final_result(self):
        self.verify_pair(LOCAL_VALUES)

    def test_type_bindings_are_separate_from_the_implementation(self):
        self.verify_pair(BINDINGS)

    def test_pattern_clauses_and_bars_in_types(self):
        self.verify_pair(NOTATION)

    def test_local_notation_and_identical_data_syntax(self):
        self.verify_pair(LOCAL)

    def test_assertions_around_effects(self):
        self.verify_pair(TRIPLES)

    def test_nested_operators_predicate_types_and_shared_symbols(self):
        self.verify_pair(JUDGMENTS)

    def test_custom_prefix_postfix_and_delimited_forms_keep_relation_arguments(self):
        self.verify_pair(WRAPPERS)

    def test_comparison_symbols_inside_builtin_control_operators(self):
        self.verify_pair(CHAINS)

    def test_predicate_type_aliases_are_values_and_respect_shadowing(self):
        self.verify_pair(ALIASES)

    def test_section_inputs_local_binders_and_applications(self):
        self.verify_pair(CONTEXT)

    def test_polymorphic_products_and_sums(self):
        self.verify_pair(PRODUCTS)

    def test_quantified_domains_are_part_of_the_proposition(self):
        self.verify_pair(QUANTIFIED)

    def test_adjacent_notation_arguments_are_one_application(self):
        self.verify_pair(APPLICATION)

    def test_section_inputs_in_constructor_and_field_types(self):
        self.verify_pair(PARAMETERIZED)

    def test_ascii_and_unicode_binders_shadow_section_inputs(self):
        self.verify_pair(BINDING_FORMS)

    def test_notation_sharing_a_quantifier_does_not_swallow_a_binder(self):
        self.verify_pair(QUANTIFIER_FORMS)

    def test_an_operator_without_a_binder_comma_keeps_its_precedence(self):
        self.verify_pair(EMBEDDED_NOTATION)

    def test_spelled_atoms_and_structured_inputs_in_outer_operators(self):
        self.verify_pair(OUTER_FORMS)

    def test_custom_equality_produces_data(self):
        self.verify_pair(PRIORITY)

    def test_generic_predicates_and_shadowing(self):
        self.verify_pair(VARIABLES)

    def test_overloaded_unknown_and_indirect_expansions_do_not_hide_holes(self):
        source = """def Fits (n m : Nat) : Prop := n ≤ m
abbrev Index (n m : Nat) : Type := Fin (n + m + 1)
infix:45 " ⪯ " => Fits
infix:45 " ⪯ " => Index
notation a " ∹ " b => Decidable (Fits a b)
example : 1 ⪯ 2 := sorry
example : 1 ∹ 2 := sorry
example : 1 ⊣ 2 := sorry
"""
        r = assess({"Unknown.lean": source})
        self.assertEqual(holes(r), positions(source))
        self.assertEqual(r["summary"]["proofs_excluded"], 0)

    def test_reopening_scoped_notation_preserves_ordinary_name_visibility(self):
        self.verify_pair(REOPEN)

    def test_precedence_and_multi_token_data_operators(self):
        self.verify_pair(COMPOUND)

    def test_embedded_proof_tactic_owns_its_semicolons(self):
        source = """def active : Nat := by
  have h : True := by §§
  exact sorry
def next : Nat := by have h : True := trivial; exact sorry
def slot : Nat := by have h : True := (by trivial); exact sorry
def rest : Nat := by have h : True := by { trivial }; exact sorry
"""
        original = None
        for tactic in ("trivial", "have hiddenClaim : True := trivial; exact hiddenClaim"):
            r = assess({"Nested.lean": source.replace("§§", tactic + "  ")})
            self.assertEqual(holes(r), positions(source))
            self.assertNotIn("hiddenClaim", json.dumps(r))
            if original is not None:
                self.assertEqual(original["score"], r["score"])
                self.assertEqual(original["findings"], r["findings"])
            original = r

    def test_direct_import_retains_sort_information(self):
        code = """import Store
example : available 0 := by sorry
example : keep Bool true := by sorry
def saved : keep Type Nat := sorry
def state : Bool := sorry
"""
        store = """def available (n : Nat) : Bool := n == 0
universe u
def keep (T : Type u) (x : T) : T := x
"""
        r = assess({"Main.lean": code, "Store.lean": store})
        self.assertEqual(holes(r), positions(code)[2:])
        self.assertEqual(r["summary"]["proofs_excluded"], 2)

    def test_equivalent_completed_proofs_cannot_fail_a_warning_gate(self):
        source = """/-- First slot in a buffer. -/
def inBounds (n : Nat) : Bool := n == 0
example : inBounds 0 := §
"""
        for expr in ("by rfl", "by\n  let witness := [0].head!\n  rfl"):
            r = assess({"Course.lean": source.replace("§", expr)})
            self.assertEqual(r["score"]["overall"], 100)
            self.assertFalse(r["findings"])
            self.assertEqual(r["summary"]["proofs_excluded"], 1)

    @unittest.skipUnless(shutil.which("lean"), "Lean required for the semantic comparison")
    def test_lean_confirms_original_exercises_and_hole_positions(self):
        for name, source in enumerate(
            (
                BOOLEANS,
                BINDINGS,
                NOTATION,
                LOCAL,
                VARIABLES,
                PRIORITY,
                TRIPLES,
                REOPEN,
                COMPOUND,
                SPECIALIZATIONS,
                SHADOWS,
                LOCAL_VALUES,
                JUDGMENTS,
                ALIASES,
                CHAINS,
                CONTEXT,
                PRODUCTS,
                QUANTIFIED,
                APPLICATION,
                PARAMETERIZED,
                OUTER_FORMS,
                EMBEDDED_NOTATION,
                BINDING_FORMS,
                QUANTIFIER_FORMS,
                WRAPPERS,
            )
        ):
            with self.subTest(case=name):
                text = source.replace("§", "sorry")
                check = subprocess.run(
                    ["lean", "--stdin"],
                    input=text,
                    text=True,
                    capture_output=True,
                    timeout=40,
                    check=False,
                )
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
                result = cli("-", "--trusted-lean", "-f", "json", text=text)
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stdout)
                errors = [d for d in report["findings"] if d["rule"] == "COR006"]
                self.assertFalse(errors)
                self.assertEqual(
                    report["summary"]["proofs_excluded"],
                    source.count("§") + source.count(" Prop where"),
                )
                self.assertEqual(holes(report), positions(source))

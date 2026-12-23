"""Exercise binding identity against Lean and check the public review result."""

import shutil
import subprocess
import unittest

from lean_assess.compiler import elaborate
from lean_assess.engine import assess_programs
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project

IMPLICIT = """set_option linter.unusedVariables false
def readOnly (load : Nat) : Nat := by assumption
def latest (first last : Nat) : Nat := by assumption
def wrapped (load : Nat) : Option Nat := some (by assumption)
def quoted (load : Nat) : Nat := ‹Nat›
def copy {α : Type} (value : α) (ignored : Bool) : α := by assumption
def supply (factory : Inhabited Nat) : Nat := by
  letI : Inhabited Nat := by assumption
  exact default
def branches (input : Nat) : Bool → Nat := fun on => if on then by assumption else 0
"""


def trusted(contents: str, baseline=None):
    source = Source("Freight.lean", contents)
    return assess_programs([project(source, elaborate(source))], Policy(), baseline)


def rows(result: dict, code: str) -> list[tuple]:
    return [
        (item["line"], item["column"], item["end_column"])
        for item in result["findings"]
        if item["rule"] == code
    ]


def unused(result: dict) -> list[tuple]:
    return rows(result, "CLR006")


class SourceParameters(unittest.TestCase):
    def test_source_mode_makes_no_claim_about_unobserved_names(self):
        report = assess_programs([project(Source("Freight.lean", IMPLICIT))], Policy())
        self.assertEqual(report["mode"], "source")
        self.assertEqual(unused(report), [])
        self.assertEqual(
            [d["parameters"] for d in report["files"][0]["declarations"]], [1, 2, 1, 1, 2, 1, 1]
        )


@unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
class ParameterUsage(unittest.TestCase):
    def test_implicit_data_use_and_nearest_value_by_execution(self):
        run = subprocess.run(
            ["lean", "--stdin"],
            input=IMPLICIT
            + """
#eval [readOnly 7, readOnly 9, latest 5 8, latest 3 6, (wrapped 2).getD 0,
  quoted 11, copy 12 true, supply ⟨15⟩, branches 21 true, branches 21 false]
""",
            text=True,
            capture_output=True,
            timeout=60,
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stdout.strip(), "[7, 9, 8, 6, 2, 11, 12, 15, 21, 0]")
        report = trusted(IMPLICIT)
        self.assertEqual(unused(report), [(3, 13, 18), (6, 34, 41)])
        self.assertEqual(rows(report, "COR006"), [])
        for item in report["findings"]:
            if item["rule"] == "CLR006":
                self.assertEqual(item["evidence"], "compiler")

    def test_shadowed_names_and_labels_have_distinct_identities(self):
        body = """structure Parcel where
  bins : Nat
def record (bins : Nat) : Parcel := { bins := 5 }
def direct (bins : Nat) : Nat := bins
def named (bins : Nat) : Nat := direct (bins := 4)
def closed (bins : Nat) : Nat → Nat := fun bins => bins + 3
def selected (bins : Nat) (v : Option Nat) : Nat :=
  match v with
  | some bins => bins
  | none => 2
def décalé (δ : Nat) («marée haute» : Nat) : Nat :=
  let «marée haute» := δ + 1
  «marée haute»
def increment (bins : Nat) : Nat := let bins := bins + 1; bins
"""
        report = trusted("\ufeff" + body.replace("\n", "\r\n"))
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual(
            unused(report), [(3, 13, 17), (5, 12, 16), (6, 13, 17), (7, 15, 19), (11, 23, 36)]
        )
        self.assertEqual(report["files"][0]["compiler"]["unclassified"], 0)

    def test_signature_dependencies_defaults_and_local_recursion(self):
        report = trusted("""namespace Ship
private def capped (base : Nat) (top : Nat := base + 3) : Nat := top
def unwrap (n : Nat) (i : Fin (n+1)) : Nat := i.val
def ignoreDefault (seed : Nat := 7) : Nat := 8
def accept (_value : Nat) (safe : True) : Bool := true
def counter (x : Nat) (skip : Bool) : Nat :=
  let rec next : Nat → Nat
    | 0 => x
    | n+1 => next n
  next 5
def decision (x : Nat) : Prop := x > 3
def dependent (x : Nat) (h : x > 0) : Nat := 0
end Ship
""")
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual(unused(report), [(4, 20, 24), (6, 24, 28)])

    def test_proof_changes_preserve_usage_in_mixed_data(self):
        text = """structure Reading where
  value : Nat
  safe : True
def pack (v : Nat) (ok : True) : Nat := v
def named (input : Nat) : Nat := pack 3 (ok := by trivial)
def within (input : Nat) : Fin 7 := ⟨1, by decide⟩
def saved (input : Nat) : Reading := { value := 4, safe := by trivial }
def localValue (input : Nat) : Nat := by
  have certificate : True := by trivial
  exact 2
def implicitValue (input : Nat) : Nat := by
  have certificate : True := by trivial
  assumption
"""
        proof_edit = text.replace("by trivial", "by have erased : input = input := rfl; sorry")
        first = trusted(text)
        second = trusted(proof_edit.replace("by decide", "by sorry"), first)
        self.assertEqual([line for line, _, _ in unused(first)], [5, 6, 7, 8])
        self.assertEqual(unused(second), unused(first))
        self.assertEqual(second["score"], first["score"])
        self.assertEqual(second["comparison"]["new"], 0)
        self.assertEqual(second["comparison"]["resolved"], 0)
        self.assertEqual(rows(second, "COR001") + rows(second, "COR006"), [])
        self.assertNotIn("erased", str(second))

    def test_rejected_or_partial_bodies_do_not_justify_nonuse(self):
        src = Source(
            "Breakwater.lean",
            """private def before (port : Nat) : Nat := 11
private def unfinished (n m k : Nat) : Nat := sorry
private def unfinishedBy (n : Nat) : Nat := by admit
private def bad (route : Nat) : Nat := "land"
private def unknown (route : Nat) : Nat := by refine ?_
private def branch (atSea : Bool) (n : Nat) : Nat := if atSea then 1 else sorry
private def rejected (n : Nat) : Nat := by
  exact 12
  exact 13
private def after (pier : Nat) : Nat := 17
""",
        )
        p = project(src, elaborate(src))
        report = assess_programs([p], Policy())
        self.assertEqual([line for line, _, _ in rows(report, "COR001")], [2, 3, 6])
        self.assertEqual([line for line, _, _ in rows(report, "COR006")], [4, 5, 9])
        self.assertEqual(unused(report), [(1, 21, 25), (10, 20, 24)])
        suppressed = assess_programs([p], Policy(ignore=("COR001", "COR006")))
        self.assertEqual(unused(suppressed), unused(report))
        self.assertEqual(rows(suppressed, "COR001") + rows(suppressed, "COR006"), [])

    def test_auto_and_optional_defaults_select_different_contexts(self):
        text = """set_option linter.unusedVariables false
def atCall (x : Nat) (n : Nat := by assumption) : Nat := n
def caller (scope : Nat) : Nat := atCall 7
def fixed (x : Nat) (n : Nat := ‹Nat›) : Nat := n
def invoke (scope : Nat) : Nat := fixed 7
def lastOf (x y : Nat) (n : Nat := ‹Nat›) : Nat := n
def sizeOfIndex (x : Nat) (i : Fin (by assumption)) : Nat := 3
def withProof (x : Nat) (n : Nat := (let _ : x = x := rfl; 2)) : Nat := n
"""
        run = subprocess.run(
            ["lean", "--stdin"],
            input=text + "#eval [caller 3, caller 9, invoke 3, invoke 9, lastOf 2 5]\n",
            text=True,
            capture_output=True,
            timeout=60,
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stdout.strip(), "[3, 9, 7, 7, 5]")
        report = trusted(text)
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual(
            [
                (row[0], text.splitlines()[row[0] - 1][row[1] - 1 : row[2] - 1])
                for row in unused(report)
            ],
            [(2, "x"), (5, "scope"), (6, "x"), (7, "i"), (8, "x")],
        )

    def test_lifted_helpers_exclude_proof_only_captures(self):
        text = """universe u
def recur {α : Type u} (mark : α) (tag : Nat) : α :=
  let rec go : Nat → α
    | 0 =>
      have : True := by trivial
      mark
    | k + 1 => go k
  go 5
def useBoth (tag total : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 =>
      have : tag = tag := rfl
      total
    | k + 1 => go k
  go tag
"""
        first = trusted(text)
        changed = trusted(text.replace("True := by trivial", "tag = tag := by sorry"), first)
        for report in (first, changed):
            self.assertEqual(rows(report, "COR001") + rows(report, "COR006"), [])
            self.assertEqual(unused(report), [(2, 36, 39)])
            self.assertEqual(report["files"][0]["compiler"]["unclassified"], 0)
        self.assertEqual(first["score"], changed["score"])
        self.assertEqual(changed["comparison"]["new"], 0)

    def test_external_or_alternate_runtime_preserves_boundary_warning(self):
        report = trusted("""def advance (value : Nat) : Nat := value + 1
@[implemented_by advance] def logical (value : Nat) : Nat := 0
@[extern "lean_sarray_propagate_mark"]
def transfer (a : @& ByteArray) (b : ByteArray) : ByteArray := b
def plain (value : Nat) : Nat := 0
""")
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual([line for line, _, _ in rows(report, "SEC003")], [2, 3])
        self.assertEqual(unused(report), [(5, 12, 17)])

    def test_repeated_parameter_names_and_nested_default_binders(self):
        report = trusted("""set_option linter.unusedVariables false
def later (n : Nat) (n : Nat) : Nat := n
def oneGroup (n n : Nat) : Nat := n
def unusual (x : Nat) (y : Nat := x) (x : Nat := 4) : Nat := y
def defShadow (x : Nat) (y : Nat := let x := 4; x) : Nat := y
def withRequirement (n : Nat) (h : n = n) : Nat := 3
def sameType (tag : Nat) (tag : Bool) : Nat := by assumption
def fromRec (n : Nat) (f : Nat → Nat := fun n => n + 1) : Nat := f 2
def named (n : Nat) (f : Nat := later (n := 3) 2) : Nat := f
""")
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual(
            unused(report),
            [
                (2, 12, 13),
                (3, 15, 16),
                (4, 39, 40),
                (5, 16, 17),
                (7, 27, 30),
                (8, 14, 15),
                (9, 12, 13),
            ],
        )

    def test_proposition_domains_are_signature_dependencies(self):
        report = trusted("""def dispatch (limit : Nat) (send : limit = limit → Nat) : Nat := send rfl
def payloadType (limit : Nat) : Type := 0 < limit → Nat
def bind (limit : Nat) (handler : 0 < limit → Nat) : Option (0 < limit → Nat) := some handler
def always (limit : Nat) : Nat := 12
def sameName (i : Nat) : (i : Nat) → Nat := fun i => i
def direct (i : Nat) : (i : Nat) → Nat := fun _ => i
def withType (i : Nat) : (i : Nat) → Fin (i+1) := fun j => ⟨j, Nat.lt_succ_self j⟩
def viaIntro (i : Nat) : (i : Nat) → Nat := by
  intro i
  assumption
""")
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual(unused(report), [(4, 13, 18), (5, 15, 16), (7, 15, 16), (8, 15, 16)])

    def test_eliminating_proofs_does_not_count_generated_arguments(self):
        text = """set_option linter.unusedVariables false
def obtainProof (key : Nat) : Nat := by
  obtain ⟨a, b⟩ : key = key ∧ True := ⟨rfl, trivial⟩
  exact 4
def viaCases (key : Nat) : Nat := by
  have h : key = key ∧ True := ⟨rfl, trivial⟩
  cases h
  exact 4
def viaHave (key : Nat) : Nat :=
  have ⟨a, b⟩ : key = key ∧ True := ⟨rfl, trivial⟩
  4
def viaLet (key : Nat) : Nat :=
  let ⟨a, b⟩ : key = key ∧ True := ⟨rfl, trivial⟩
  4
def viaMatch (key : Nat) : Nat :=
  match (show key = key ∧ True from ⟨rfl, trivial⟩) with
  | ⟨_, _⟩ => 4
def inBranch (key : Nat) : Nat :=
  match (show key = key ∧ True from ⟨rfl, trivial⟩) with
  | ⟨_, _⟩ => key
def viaAssumption (key : Nat) : Nat := by
  obtain ⟨a, b⟩ : key = key ∧ True := ⟨rfl, trivial⟩
  assumption
"""
        first = trusted(text)
        second = trusted(text.replace("key = key", "0 = 0"), first)
        self.assertEqual([v[0] for v in unused(first)], [2, 5, 9, 12, 15])
        self.assertEqual(unused(second), unused(first))
        self.assertEqual(rows(first, "COR006") + rows(second, "COR006"), [])
        self.assertEqual(first["score"], second["score"])
        self.assertEqual(second["comparison"]["new"], 0)
        self.assertEqual(second["comparison"]["resolved"], 0)

    def test_strict_linter_messages_are_projected_before_scoring(self):
        text = """set_option warningAsError true
def encode (key : Nat) : Fin 10 := ⟨3, by decide⟩
def useKey (key : Nat) : Nat := by assumption
def partialData (key : Nat) : Fin 10 := ⟨sorry, by sorry⟩
def inconsistent (key : Nat) : Nat := "hold"
def neighbor (key : Nat) : Nat := 9
"""
        first = trusted(text)
        second = trusted(text.replace("by decide", "by have : key = key := rfl; sorry"), first)
        for result in (first, second):
            self.assertEqual([v[0] for v in unused(result)], [2, 6])
            self.assertEqual([v[0] for v in rows(result, "COR006")], [5])
            self.assertEqual([v[0] for v in rows(result, "COR001")], [4])
        self.assertEqual(first["score"], second["score"])
        self.assertEqual(second["comparison"]["new"], 0)
        self.assertEqual(second["comparison"]["resolved"], 0)

    def test_generated_placeholder_only_in_data(self):
        report = trusted("""import Lean
open Lean Elab Term
elab "unfinishedValue" : term <= expected => Lean.Meta.mkSorry expected false
set_option linter.unusedVariables false
def hole (spare : Nat) : Nat := unfinishedValue
def noParams : Nat := unfinishedValue
def bounded (spare : Nat) : Fin 7 := ⟨3, unfinishedValue⟩
set_option warningAsError true
def strictHole (spare : Nat) : Nat := unfinishedValue
def strictNoParams : Nat := unfinishedValue
def strictBounded (spare : Nat) : Fin 7 := ⟨3, unfinishedValue⟩
def defaultData (spare : Nat) (a : Nat := unfinishedValue) : Nat := a
def proofDefault (spare : Nat) (ok : True := unfinishedValue) : Nat := 7
def onlyDefault (a : Nat := unfinishedValue) : Nat := a
def explicitHole (spare : Nat) : Nat := sorry
""")
        self.assertEqual(rows(report, "COR006"), [])
        self.assertEqual([v[0] for v in unused(report)], [7, 11, 13])
        holes = [item for item in report["findings"] if item["rule"] == "COR001"]
        self.assertEqual([v["line"] for v in holes], [5, 6, 9, 10, 12, 14, 15])
        for hole in holes[:-1]:
            self.assertEqual((hole["column"], hole["evidence"]), (1, "compiler"))
        self.assertEqual((holes[-1]["column"], holes[-1]["evidence"]), (41, "source"))

    def test_proof_induction_recursors_and_data_premises(self):
        text = """set_option linter.unusedVariables false
def charge (key : Nat) : Nat := by
  have h : key = key ∧ True := ⟨rfl, trivial⟩
  induction h
  exact 4
def supplied (key : Nat) : Nat := by
  have h : key = key ∧ True := ⟨rfl, trivial⟩
  induction h
  assumption
def viaEq (key : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) 3 (show key = key from rfl)
def viaND (key : Nat) : Nat := Eq.ndrec (motive := fun _ => Nat) 3 (show key = key from rfl)
def needData (key : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) key (show key = key from rfl)
def applyTail (key : Nat) : Nat :=
  Eq.rec (motive := fun _ _ => Nat → Nat) id (show key = key from rfl) key
def dataHole (key : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) sorry (show key = key from rfl)
def proofHole (key : Nat) : Nat := Eq.rec (motive := fun _ _ => Nat) 3 (show key = key from by sorry)
def viaOn (key : Nat) : Nat := Eq.ndrecOn (motive := fun _ => Nat) (show key = key from rfl) 3
"""
        first = trusted(text)
        changed = trusted(text.replace("key = key", "0 = 0"), first)
        for report in (first, changed):
            self.assertEqual(rows(report, "COR006"), [])
            self.assertEqual([v[0] for v in unused(report)], [2, 10, 11, 16, 17])
            self.assertEqual([v[0] for v in rows(report, "COR001")], [15])
            self.assertEqual(report["files"][0]["compiler"]["unclassified"], 0)
        self.assertEqual(first["score"], changed["score"])
        self.assertEqual(changed["comparison"]["new"], 0)
        self.assertEqual(changed["comparison"]["resolved"], 0)

    def test_only_data_field_defaults_affect_unused_structures(self):
        text = """import Lean
open Lean Elab Term
elab "gapReading" : term <= expected => Lean.Meta.mkSorry expected false
set_option warningAsError true
structure Gauge where
  units : Nat := gapReading
structure Confirm where
  units : Nat := 1
  cert : True := gapReading
structure Inner where
  units : Fin 8 := ⟨1, gapReading⟩
structure Meter where
  units : Fin 8 := ⟨gapReading, gapReading⟩
class Tick (α : Type) where
  read : α → Nat := fun _ => gapReading
structure Derived extends Gauge where
  label : String := "s"
structure Curve extends Confirm where
  units := gapReading
structure Direct where
  units : Nat := sorry
structure Cert : Prop where
  ok : True := gapReading
def seen (unused : Nat) := 3
"""
        for option in ("true", "false"):
            result = trusted(text.replace("warningAsError true", f"warningAsError {option}"))
            self.assertEqual(rows(result, "COR006"), [])
            self.assertEqual(result["files"][0]["compiler"]["unclassified"], 0)
            self.assertEqual([v[0] for v in unused(result)], [24])
            holes = [item for item in result["findings"] if item["rule"] == "COR001"]
            self.assertEqual([v["line"] for v in holes], [5, 12, 14, 18, 21])
            self.assertEqual([v["evidence"] for v in holes], ["compiler"] * 4 + ["source"])
            self.assertEqual([v["column"] for v in holes], [1, 1, 1, 1, 18])

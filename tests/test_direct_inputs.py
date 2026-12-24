"""Keep the argument chosen by Lean, even when the proof is written first."""

from __future__ import annotations

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.scoring import gate
from tools.call_study import MODES, direct

from .test_assertions import evaluate
from .test_recursive_blocks import source

# % marks a program hole and ?p marks evidence. Labels are independent of the
# lexer and apply before replacing the markers with identical source tokens.
FUNCTIONS = """set_option linter.unusedVariables false
namespace Fill
def choose (n : Nat) (ok : True) (k : Nat) : Nat := n + k
def take (ok : True) (n : Nat) : Nat := n
def secure (n : Nat) (ok : True) : Nat := n
def generic (x : α) (ok : True) (y : α) := x
def typed.{u} {α : Type u} (x : α) (ok : True) (y : α) := x
def testProp (P : Prop) (valid : P) (x : Nat) : Nat := x
def bounded : ∀ (n : Nat), n < 3 → Nat → Nat := fun n _ k => n + k
def arrow : (n : Nat) → (ok : n < 3) → Nat → Nat := fun n _ k => n + k
def withDefault (n := 2) (ok : True := trivial) (k := 1) := n + k
abbrev batch := choose
abbrev renamed := @choose
end Fill
section
variable {α : Type}
def fromSection (x : α) (ok : True) (y : α) := x
end
namespace Store
export Fill (choose)
end Store
open Fill
def implicitArg : Nat := @generic Nat % ?p % + %
def explicitArg : Nat := @typed Nat % ?p % + %
def grouped : Nat := (typed (α := Nat) %) ?p % + %
def variableArg : Nat := @fromSection Nat % ?p % + %
def evidence : Nat := testProp True ?p %
def library : Nat := bounded % ?p % + arrow % ?p %
def ordinaryAlias := batch % ?p % + renamed % ?p %
def viaExport := Store.choose % ?p %
def defaulted := withDefault % ?p % + withDefault (ok := ?p)
def reorder := choose ?p (n := %) %
def after := choose % % (ok := ?p)
def named := choose (k := %) (n := %) (ok := ?p)
def partialCall := ((choose %) ?p) %
def tactic := take (by exact ?p) (by exact %)
def dataFirst := secure (by exact %) (by exact ?p)
def same (take : Nat → Nat) := take %
def within := (let take (x : Nat) := x; take %) + take ?p %
def reused := (fun take : Nat → Nat => take %) id + take ?p %
def late : Nat := take (n := ?_) (ok := ?_)
where finally
  · exact ?p
  · exact %
def deferred : Nat := by
  refine take (n := ?_) (ok := ?_)
  · exact ?p
  · exact %
def delayed (n : Nat) : Fin 8 :=
  if n == 0 then ⟨3, ?_⟩ else ⟨%, ?_⟩
where finally all_goals
  exact ?p
def indices (n : Nat) (available : True) : Nat :=
  match n with
  | 0 => %
  | k + 1 => indices k ?p
def dependent (op : ∀ a b : Nat, a ≤ b → Nat) := op % % ?p + %
def pending : Nat :=
  let _ := take
  by exact %
def pendingProof : Nat :=
  let _ := take (by exact ?p)
  by exact %
def pendingInline : Nat := (let _ := take; by exact %)
def afterEvidence : Nat :=
  have _ : True := by exact ?p
  let _ := take
  by exact %
def afterAction : Nat := Id.run do
  let _ := take
  do return %
def pendingLocal : Nat :=
  let rec partialUse (x : Nat) := take ?p x
  by exact partialUse %
"""

LIBRARY = """set_option linter.unusedVariables false
structure Tray where
  bins : List Nat
def Tray.read (n : Nat) (ok : True) (t : Tray) : Nat := n
def through (xs : List Nat) : Nat := xs.reverse.head ?p + %
def arrayEnd (xs : List Nat) : Nat := xs.toArray.back ?p + %
def first (xs : Array Nat) : Nat := xs.toList.head ?p + %
def linked (xs : Array Nat) : Nat := xs.toList.reverse.head ?p + %
def fieldOf (t : Tray) : Nat := t.bins.head ?p + %
def otherSlot (t : Tray) : Nat := t.read % ?p + %
def shadow (xs : List Nat) : Nat := let xs := (7, 8); xs.1 + %
def divisor (n : Nat) : Nat := n.divExact % ?p + Nat.divExact % % ?p
def listMin (xs : List Nat) : Nat := xs.min ?p + List.min xs ?p + %
def listMax (xs : List Nat) : Nat := xs.max ?p + List.max xs ?p + %
def listBy (xs : List Nat) : Nat := xs.minOn Nat.succ ?p + List.maxOn Nat.succ xs ?p + %
def indexBy (xs : List Nat) : Nat :=
  xs.maxIdxOn Nat.succ ?p + List.minIdxOn Nat.succ xs ?p + %
def headOf (xs : List Nat) : Nat := xs.head ?p + List.getLast xs ?p + %
def arrayOf (xs : Array Nat) : Nat := xs.min ?p + Array.max xs ?p + xs.back ?p + %
def small (xs : Array Nat) := (xs.eraseIdx % ?p).size + %
def update (xs : Array Nat) := (xs.set % % ?p).size + %
def swap (xs : Array Nat) := (Array.swap xs % % ?p ?p).size + %
def opt (o : Option Nat) : Nat := o.get ?p + Option.get o ?p + %
def literal : Nat := Array.back (α := Nat) #[%] ?p + @List.head Nat [%] ?p
def explicit : Nat := (@Array.set Nat #[%] % % ?p).size
"""

MODEL = """namespace Store
def reserve (n : Nat) (_valid : True) : Nat := n
end Store
"""


def exercise(template: str, proof: str) -> tuple[str, list[tuple[int, int]]]:
    lines, values = [], []
    for n, row in enumerate(template.splitlines(), 1):
        line = ""
        for index, part in enumerate(row.replace("?p", proof).split("%")):
            if index:
                values.append((n, len(line) + 1))
                line += "sorry"
            line += part
        lines.append(line)
    return "\n".join(lines) + "\n", values


def errors(result):
    return [
        (item["line"], item["column"]) for item in result["findings"] if item["severity"] == "error"
    ]


def assert_inputs(case, read, template, values, proofs, *, max_uncertain=0):
    """Compare identical markers and a proof-only edit against the same answer key."""
    case.assertEqual(template.count("?p"), proofs)
    baseline = None
    for proof in ("sorry", "(let proofMarker : Nat := 0; sorry)"):
        code, expected = exercise(template, proof)
        case.assertEqual(len(expected), values)
        report = read(code, baseline)
        case.assertEqual(errors(report), expected)
        case.assertLessEqual(report["summary"]["uncertain_regions"], max_uncertain)
        case.assertNotIn("proofMarker", json.dumps(report))
        case.assertEqual(gate(report, fail_on="error")["passed"], baseline is not None)
        if baseline:
            case.assertEqual(report["score"], baseline["score"])
            case.assertEqual(report["comparison"]["retained"], len(baseline["findings"]))
            case.assertEqual(report["comparison"]["new"], 0)
            case.assertEqual(report["comparison"]["resolved"], 0)
        baseline = report


class DirectInputs(unittest.TestCase):
    def test_grid(self):
        prior = None
        for stage in MODES:
            study = direct(stage)
            self.assertEqual(len(study.proofs), 392)
            self.assertEqual(len(study.values), 752 if stage in {"fault", "edit"} else 0)
            review = source(study.code(), prior)
            self.assertEqual(errors(review), [(i, j) for _, i, j in study.values])
            self.assertEqual(review["summary"]["units"], 330)
            self.assertEqual(gate(review, fail_on="error")["passed"], stage != "fault")
            self.assertNotIn("priorToken", json.dumps(review))
            if stage in {"proof", "edit"} and prior:
                self.assertEqual(review["score"], prior["score"])
                self.assertEqual(review["comparison"]["retained"], len(prior["findings"]))
            elif stage == "repair":
                self.assertEqual(review["comparison"]["resolved"], 752)
            prior = review

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_grid_native(self):
        valid = evaluate(direct("valid").code(run=True))
        self.assertEqual(valid["summary"]["checks"], 300)
        self.assertEqual(errors(valid), [])
        study = direct("edit")
        edited = evaluate(study.code())
        self.assertEqual(errors(edited), [(i, j) for _, i, j in study.values])
        self.assertNotIn("priorToken", json.dumps(edited))
        repaired = evaluate(direct("repair").code(), edited)
        self.assertEqual(errors(repaired), [])
        self.assertEqual(repaired["comparison"]["resolved"], 752)

    def check_proof_changes(self, read):
        for template in [FUNCTIONS, LIBRARY]:
            before = None
            for proof in ["sorry", "(by have sealedValue : True := trivial; exact sorry)"]:
                code, wanted = exercise(template, proof)
                review = read(code, before)
                self.assertEqual(errors(review), wanted)
                self.assertNotIn("sealedValue", json.dumps(review))
                if before:
                    self.assertEqual(before["score"], review["score"])
                    self.assertEqual(review["comparison"]["new"], 0)
                    self.assertEqual(review["comparison"]["resolved"], 0)
                before = review

    def test_source(self):
        self.check_proof_changes(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_native(self):
        self.check_proof_changes(evaluate)

    def test_named_imports(self):
        forms = [
            ("", "Store.reserve"),
            ("open Store", "reserve"),
            ("open Store (reserve)", "reserve"),
            ("open Store renaming reserve → book", "book"),
        ]
        for intro, name in forms:
            body = f"{intro}\ndef order := {name} sorry sorry\n"
            program = {"Store/Stock.lean": MODEL, "Orders.lean": "import Store.Stock\n" + body}
            self.assertEqual(errors(assess(program)), [(3, 15 + len(name))])
            program["Orders.lean"] = body
            self.assertEqual(len(errors(assess(program))), 2)

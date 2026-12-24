"""Position checks for mixed constructor arguments, goal scopes and local receivers."""

from __future__ import annotations

import json
import shutil
import unittest
from itertools import permutations

from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import errors, exercise
from .test_recursive_blocks import source

# % and ?p have distinct roles before being replaced by identical Lean text.
GOALS = """structure Load where
  checked : True
  count : Nat
def manual : Load := Load.mk % (checked := ?p)
def automatic : Load := .mk % (checked := ?p)
def explicit : Load := Load.mk ?p (count := %)
def named : Load := Load.mk ?units (checked := ?ok)
where finally
  case units => exact %
  case ok => exact ?p
def focused : Load := by
  refine .mk ?units (checked := ?ok)
  case ok => exact ?p
  case units => exact %
def grouped : Load := by
  refine ⟨?ok, ?units⟩
  (case ok => exact ?p); (case units => exact %)
def together : Load := by
  refine ⟨?ok, ?units⟩
  case ok | units => exact %
def same : Load := ⟨?ok, ?units⟩
where finally
  case ok | units => exact (by exact %)
def reverse : Load := by
  refine ⟨?ok, ?units⟩
  case units | ok => exact %
def braces : Load := by
  refine ⟨?_, ?_⟩
  { exact ?p }
  { exact (by exact %) }
def withTerm : Load :=
  let current : Nat := 1
  ⟨?ok, current + %⟩
where finally
  case ok => exact ?p
def withTactic : Load :=
  let _ := 1
  by
    refine ⟨?ok, ?units⟩
    case ok => exact ?p
    case units => exact %
def separate : Load :=
  let earlier : Load := by
    refine ⟨?_, 3⟩
    exact ?p
  ⟨earlier.checked, ?_⟩
where finally
  · exact %
def independent : Load :=
  let earlier : Load := by
    refine ⟨trivial, ?_⟩
    exact %
  ⟨?_, earlier.count⟩
where finally
  · exact ?p
def fin : Fin 7 := Fin.mk % (isLt := ?p)
def atFin : Fin 7 := @Fin.mk 7 % (isLt := ?p)
structure Measure (α : Type) where
  checked : True
  value : α
def withMeasure : Measure Nat := @Measure.mk Nat % (checked := ?p)
def measured : Measure Nat := Measure.mk (α := Nat) % (checked := ?p)
"""

LOCALS = """def choose (x : Nat) (safe : True) : Nat := x
def localName : Nat :=
  let choose (safe : True) (x : Nat) := x
  choose % (safe := ?p)
def twice : Nat :=
  let add (x : Nat) (safe : True) := x
  add (safe := ?p) (x := %) + add % (safe := ?p)
def trailing : Nat := put % (safe := ?p)
where put (safe : True) (x : Nat) := x
def within (xs : Array Nat) : Nat :=
  let xs : List Nat := xs.toList
  xs.head ?p + %
def viaLet : Nat :=
  let n : Nat := 12
  n.divExact % ?p
def viaExample : Nat :=
  let xs : Array Nat := #[1,2]
  xs.back ?p + %
def viaDo : IO Nat := do
  let xs : List Nat := [2]
  return xs.head ?p + %
def viaHave : Nat := by
  have xs : List Nat := [4]
  exact xs.head ?p + %
def viaFun : Nat := (fun xs : List Nat => xs.head ?p + %) [12]
def viaBinders : Nat := (fun (x y : List Nat) => x.head ?p + y.getLast ?p + %) [2] [3]
def viaGroup (xs : List Nat) := (xs).head ?p + ((xs)).head ?p + %
def viaChain (xs : List Nat) := (xs.toArray).back ?p + (xs).reverse.head ?p + %
def typedList (xs : List Nat) : Nat := (xs : List Nat).head ?p + %
def typedLiteral : Nat := ([1, 2] : List Nat).head ?p + %
def doubleGroup : Nat := ((#[2, 3] : Array Nat)).back ?p + %
def typedValue : Nat := (6 : Nat).divExact % ?p + %
def composed : Nat := (#[1, 2] : Array Nat).toList.getLast ?p + %
def converted (x : Nat) := (fun n (ys : List Nat) => ys.head ?p + n) x [1] + %
def explicitTerm (x : Nat) := (show List Nat from [x]).head ?p + %
def viaHelper : Nat :=
  let next (xs : List Nat) : Nat := xs.head ?p + %
  next [1]
def viaWhere : Nat := next [1]
where next (xs : List Nat) : Nat := xs.head ?p + %
def viaBinder (work : (n : Nat) → (proof : True) → Nat) : Nat := work % (proof := ?p)
"""

NAMES = """namespace Depot
structure Box where
  value : Nat
def Box.pick (b : Box) (checked : True) (n : Nat) := b.value + n
def Box.next (b : Box) : Box := b
def here (b : Box) := b.pick ?p %
end Depot
namespace Truck
structure Box where
  value : Nat
def Box.pick (b : Box) (x y : Nat) := b.value + x + y
def shifted (b : Depot.Box) := b.next.pick ?p %
def direct (b : Depot.Box) := b.pick ?p %
def both (b : Box) := b.pick % %
def localName (b : Depot.Box) :=
  let b : Box := ⟨b.value⟩
  b.pick % %
def changeBack (b : Depot.Box) :=
  (let b : Box := ⟨b.value⟩; b.pick % %) + b.pick ?p %
end Truck
namespace Hub
open Depot renaming Box → Bin
def read (b : Bin) := b.pick ?p %
end Hub
"""


def partial_names() -> str:
    """Give each slot to a positional argument with all later names reserved."""
    rows = ["structure Packet where", "  left : Nat", "  enough : True", "  right : Nat"]
    fields = {"left": "%", "enough": "?p", "right": "%"}
    for i, order in enumerate(permutations(fields)):
        terms = " ".join(
            fields[key] if j == 0 else f"({key} := {fields[key]})" for j, key in enumerate(order)
        )
        for stem in ("Packet.mk", ".mk", "merge"):
            name = stem.replace(".", "")
            if stem == "merge":
                rows += [
                    f"def local{i} : Nat :=",
                    "  let merge (left : Nat) (enough : True) (right : Nat) := left + right",
                    f"  merge {terms}",
                ]
            else:
                rows.append(f"def use{name}{i} : Packet := {stem} {terms}")
    return "\n".join(rows)


CASES = "\n".join(
    ("set_option linter.unusedVariables false", GOALS, LOCALS, NAMES, partial_names())
)


class LocalResults(unittest.TestCase):
    def check_calls(self, read):
        baseline = None
        for proof in ("sorry", "(let proofOnlyToken : Nat := 0; sorry)"):
            code, wanted = exercise(CASES, proof)
            self.assertEqual(len(wanted), 89)
            report = read(code, baseline)
            self.assertEqual(errors(report), wanted)
            self.assertNotIn("proofOnlyToken", json.dumps(report))
            self.assertTrue(
                all(e["rule"] == "COR001" for e in report["findings"] if e["severity"] == "error")
            )
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(report, fail_on="error")["passed"], baseline is not None)
            if baseline:
                self.assertEqual(report["score"], baseline["score"])
                self.assertEqual(report["comparison"]["retained"], len(baseline["findings"]))
            baseline = report

    def test_source(self):
        self.check_calls(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler(self):
        self.check_calls(evaluate)

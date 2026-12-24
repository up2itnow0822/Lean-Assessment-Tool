"""Compare section variables, local shadowing and labels with Lean."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import errors, exercise
from .test_recursive_blocks import source

# These bodies introduce one additional argument. The group below them
# does not. The extra argument is present in Lean's type even when a proof
# alone refers to offset. Named argument and field labels do not capture it.
CAPTURE = (
    "offset + x + y",
    "let subtotal := offset + x; subtotal + y",
    "let subtotal := x + y; subtotal + offset",
    "by exact x + offset + y",
    "(offset : Nat) + x + y",
    "(by exact offset : Nat) + x + y",
    "let amount : Nat := offset; amount + x + y",
    "let _ := offset; x + y",
    "let offset := offset + 1; offset + x + y",
    "let first := offset; let offset := y; first + x + offset",
    "have _ : offset = offset := rfl; x + y",
    "have _ : True := by let _ := offset; trivial\n  x + y",
    "let add (n : Nat) := n + offset; add x + y",
    "let add (offset : Nat) := offset + 1; add x + y + offset",
    "(fun z => z + offset) x + y",
    "(fun offset => offset + x) y + offset",
    "total (offset := offset) x + y",
    "({ offset := offset, value := x } : Box).value + y",
    "({ offset, value := x } : Box).offset + y",
    "let data : Vector Nat offset := .replicate offset x; data.size + y",
    "let data : Vector Nat offset := .replicate _ x; data.size + y",
    "match some x with | some a => a + offset | none => y",
    "match some x with | some offset => offset + y | none => offset",
    "if let some offset := some x then offset else offset + y",
    "if let some amount := some offset then amount else y",
    "if x == 0 then (let offset := x; offset + y) else offset",
    "Id.run do\n    let subtotal := x + y\n    return subtotal + offset",
    "Id.run do\n    let offset := offset + x\n    return offset + y",
    "Id.run do\n    let mut acc := x\n    for item in [x,y] do acc := acc + item\n    return acc + offset",
    "Id.run do\n    if x > y then\n      let offset := x\n      return offset\n    return offset + y",
    "offset.succ + x + y",
    "fee x + y where\n  fee (load : Nat) := load + offset",
    "fee x + y + offset where\n  fee (offset : Nat) := offset + 1",
    "let value := (let offset := x; offset); value + offset + y",
    "let _proof : offset = offset := rfl; x + y",
    "let rec step (n : Nat) := match n with | 0 => offset | k+1 => step k; step x + y",
    "let post := fun v => v + offset; post x + y",
    "if offset : x = offset then x else y",
    "match offset : some (offset + x) with | none => y | some n => n",
    "let key : Fin (offset + 1) := ⟨0, by omega⟩\n  key.val + y",
    "let g := fun (z : Fin (offset + 1)) => y + z.val\n  g ⟨0, by omega⟩",
    "(show Nat from offset + x) + y",
    "have f : ∀ offset : Nat, offset + 0 = offset := by simp\n  x + y + offset",
    "let g := fun z => offset + z\n  let offset := g x\n  offset + y",
    "let f (z : Fin (offset + 1)) := z.val + y\n  f ⟨0, by omega⟩",
    "let q : (Nat × Fin offset) → Nat := fun p => p.1\n  x + y",
    "have t : offset.succ > 0 := Nat.succ_pos _\n  x + y",
    "let (a, offset) := (offset, y)\n  a + offset",
    "match x, offset with | _, offset => offset",
    "(fun (_, offset) => offset) (x,offset)",
    "Id.run do\n    let some offset := some x | return offset\n    return offset",
)
NO_CAPTURE = (
    "x + y",
    "let offset := 5; offset + x + y",
    "let offset : Nat := x; offset + y",
    "let mutValue := 1; let offset := mutValue; offset + x + y",
    "let add (offset : Nat) := offset + 1; add x + y",
    "(fun offset => offset + x) y",
    "(fun (offset : Nat) => offset + x) y",
    "total (offset := x) y",
    "({ offset := y, value := x } : Box).offset",
    "({ value := x, offset := y } : Box).offset",
    "let data := Box.mk x y; data.offset",
    "have _ : True := by let offset : Nat := x; trivial\n  x + y",
    "have offset : Nat := x; offset + y",
    "match some x with | some offset => offset + y | none => 0",
    "match (x, y) with | (offset, val) => offset + val",
    "if let some offset := some x then offset else y",
    "Id.run do\n    let offset := x\n    return offset + y",
    "Id.run do\n    let mut offset := x\n    offset := offset + y\n    return offset",
    "Id.run do\n    let mut acc := x\n    for offset in [x, y] do acc := acc + offset\n    return acc",
    "fee x + y where\n  fee (offset : Nat) := offset + 1",
    "let value := (let offset := x; offset); value + y",
    "let rec step (offset : Nat) := match offset with | 0 => y | k+1 => step k; step x",
    "let post := fun offset => offset + y; post x",
    "let data := some x; match data with | some offset => offset | none => y",
    "by\n    let offset := x\n    exact offset + y",
    "if offset : x = y then x else y",
    "match offset : x with | 0 => y | n+1 => n",
    "let mutator := fun (offset : Nat) => offset + y\n  mutator x",
    "aux y + x where\n    wrap (z : Nat) := z + 1\n    aux (offset : Nat) := wrap offset",
    "have f : ∀ offset : Nat, offset + 0 = offset := by simp\n  x + y",
    "have f : ∀ n : Nat, n + 0 = n := by intro offset; rfl\n  x + y",
    "let offset : Nat := x\n  let offset : Nat := offset + 1\n  offset + y",
    "let f (offset : Nat) (n : Nat) := offset + n\n  f x y",
    "match (x,y) with | (a,offset) => a + offset",
    "let (a, offset) := (x, y)\n  a + offset",
    "let ⟨a, offset⟩ := (x, y)\n  a + offset",
    "match x, y with | _, offset => offset",
    "let f := fun (_, offset) => offset\n  f (x, y)",
    "(fun (_, offset) => offset) (x,y)",
    "Id.run do\n    let some offset := some x | return y\n    return offset",
    "Id.run do\n    let ⟨a, offset⟩ ← pure (x,y)\n    return a + offset",
)
HEADER = """set_option linter.unusedVariables false
def total (offset : Nat) (x : Nat) := offset + x
structure Box where
  offset : Nat
  value : Nat
section
variable (offset : Nat)
"""


def template():
    clauses = []
    calls = []
    for i, body in enumerate(CAPTURE + NO_CAPTURE):
        name = f"route{i}"
        clauses.append(f"def {name} (x : Nat) (_ok : True) (y : Nat) : Nat :=\n  {body}\n")
        extra = "% " if i < len(CAPTURE) else ""
        calls.append(f"def target{i} := {name} {extra}% ?p %\n")
    return HEADER + "".join(clauses) + "end\n" + "".join(calls)


INVOICE = """section
variable (shipment : Nat)
/-- Add a handling fee. -/
def weigh (load : Nat) (_checked : True) (fee : Nat) : Nat :=
  let subtotal := shipment + load
  subtotal + fee
/-- Count the checked items. -/
def countItems (load : Nat) (_checked : True) : Nat :=
  have _ : shipment = shipment := rfl
  load
end
"""
ORDERS = """/-- Check the first order. -/
def firstOrder : Nat := weigh 12 % ?p 3
/-- Check the second order. -/
def secondOrder : Nat := countItems 9 % ?p
/-- Check the final order. -/
def lastOrder : Nat := weigh (fee := %) 8 2 (_checked := ?p)
"""
PROOFS = ("sorry", "(let proofMarker : Nat := 0; sorry)")


class CapturedInputs(unittest.TestCase):
    def check_all(self, read):
        cases = template()
        self.assertEqual(cases.count("?p"), 92)
        baseline = None
        for proof in PROOFS:
            code, expected = exercise(cases, proof)
            self.assertEqual(len(expected), 235)
            report = read(code, baseline)
            self.assertEqual(errors(report), expected)
            self.assertNotIn("proofMarker", json.dumps(report))
            self.assertEqual(gate(report, fail_on="error")["passed"], baseline is not None)
            if baseline:
                self.assertEqual(baseline["score"], report["score"])
                self.assertEqual(len(baseline["findings"]), report["comparison"]["retained"])
            baseline = report

    def test_body_references(self):
        self.check_all(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_body_references_compiler(self):
        self.check_all(evaluate)

    def check_invoice(self, read):
        previous = None
        for proof in PROOFS:
            code, expected = exercise(INVOICE + ORDERS, proof)
            result = read(code, previous)
            self.assertEqual(errors(result), expected)
            self.assertEqual(result["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(result, fail_on="error")["passed"], previous is not None)
            for kind in ("json", "text", "sarif", "markdown", "html"):
                self.assertNotIn("proofMarker", render(result, kind))
            if previous:
                self.assertEqual(result["score"], previous["score"])
                self.assertEqual(result["comparison"]["retained"], 3)
            previous = result
        fixed = INVOICE + ORDERS.replace("%", "5").replace("?p", PROOFS[1])
        improved = read(fixed, previous)
        self.assertEqual(improved["findings"], [])
        self.assertEqual(improved["comparison"]["resolved"], 3)
        self.assertEqual(improved["score"]["overall"], 100)
        self.assertTrue(gate(improved, fail_on="info")["passed"])
        guards = "#guard firstOrder == 20\n#guard secondOrder == 5\n#guard lastOrder == 15\n"
        complete = read(fixed.replace(PROOFS[1], "trivial") + guards)
        self.assertEqual(complete["summary"]["checks"], 3)
        self.assertEqual(complete["findings"], [])

    def test_adjustments(self):
        self.check_invoice(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_adjustments_compiler(self):
        self.check_invoice(evaluate)

    def test_imported_function(self):
        for proof in PROOFS:
            calls, expected = exercise("import Invoice\n" + ORDERS, proof)
            result = assess({"Invoice.lean": INVOICE, "Orders.lean": calls})
            self.assertEqual(errors(result), expected)
            self.assertNotIn("proofMarker", json.dumps(result))

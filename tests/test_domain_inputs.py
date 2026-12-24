"""Keep the program arguments when a binder or a goal has a familiar name."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import assert_inputs, errors, exercise
from .test_recursive_blocks import source

# The type of an input can bind a name locally. In the second set at
# least one reference is to the section parameter.
LOCAL_DOMAINS = (
    "∀ offset : Nat, offset = offset",
    "forall offset : Nat, offset ≤ offset",
    "∀ offset, offset = x",
    "∀ (offset : Nat), offset = offset",
    "∀ {offset : Nat}, offset = offset",
    "∀ n offset : Nat, n = offset",
    "∀ (n offset : Nat), n = offset",
    "∀ (offset : Nat) (n : Fin (offset + 1)), n.val ≤ offset",
    "∀ offset : Nat, ∃ n : Nat, n = offset",
    "∀ n : Nat, ∃ offset : Nat, n = offset",
    "∃ offset : Nat, offset = x",
    "∃ offset, offset = x",
    "(offset : Nat) → offset = offset",
    "(offset : Nat) → (n : Fin (offset + 1)) → n.val ≤ offset",
    "(∀ offset : Nat, offset = offset) ∧ True",
    "True → ∀ offset : Nat, offset = offset",
    "True ∧ (∃ offset : Nat, offset = x)",
    "((offset : Nat) → offset = offset) ∧ x = x",
    "((offset : Nat) → offset = offset) → True",
    "(∀ offset : Nat, offset = offset) ↔ True",
    "Holds (fun offset => offset = x)",
    "Holds (fun (offset : Nat) => offset = x)",
    "numberEq (offset := x) x",
)
OUTER_DOMAINS = (
    "∀ key : Nat, key = offset",
    "∀ n offset : Fin (offset + 1), n = offset",
    "∀ (offset : Fin (offset + 1)), offset = offset",
    "∀ (key : Fin (offset + 1)), key.val ≤ offset",
    "∀ (n : Fin (offset + 1)) (offset : Nat), n.val = offset",
    "∃ n : Nat, offset = n",
    "(offset : Fin (offset + 1)) → offset = offset",
    "(key : Nat) → key = offset",
    "(∀ offset : Nat, offset = offset) ∧ offset = x",
    "(∃ offset : Nat, offset = x) → x = offset",
    "(x = offset) ∧ ∀ offset : Nat, offset = offset",
    "((offset : Nat) → offset = offset) ∧ x = offset",
    "Holds (fun key => key = offset)",
    "numberEq (offset := offset) x",
)
# The payload is a value even when its type contains a predicate.
LOCAL_DATA = (
    "(offset : Nat) → Nat",
    "(offset : Nat) → Fin (offset + 1)",
    "(offset : Nat) × Fin (offset + 1)",
    "{offset : Nat // offset < 5}",
    "List {offset : Nat // offset < 5}",
)
OUTER_DATA = (
    "(key : Nat) → Fin (offset + 1)",
    "(offset : Fin (offset + 1)) → Nat",
    "{key : Nat // key < offset}",
    "(offset : Fin (offset + 1)) × Nat",
)
PREPARE = """set_option linter.unusedVariables false
def Holds (f : Nat → Prop) : Prop := f 3
def numberEq (offset x : Nat) : Prop := offset = x
section
variable (offset : Nat)
"""


def domains():
    definitions = []
    applications = []
    for section, proof, items in [
        (False, True, LOCAL_DOMAINS),
        (True, True, OUTER_DOMAINS),
        (False, False, LOCAL_DATA),
        (True, False, OUTER_DATA),
    ]:
        for term in items:
            i = len(definitions)
            param = f"(_p : {term})" if proof else f"(_p : True) (_payload : {term})"
            definitions.append(f"def weigh{i} (x : Nat) {param} (y : Nat) : Nat := x + y")
            extra = "% " if section else ""
            data = "" if proof else "% "
            applications.append(f"def order{i} : Nat := weigh{i} {extra}% ?p {data}%")
    return PREPARE + "\n".join(definitions + ["end"] + applications) + "\n"


LOCAL_GOALS = (
    "⟨?offset, x + y⟩\nwhere finally\n  case offset => exact trivial",
    "⟨?offset, x + y⟩\nwhere finally\n  case' offset => exact trivial",
    "⟨?offset, x + y⟩\nwhere finally\n  · exact trivial",
    "⟨trivial, ?offset⟩\nwhere finally\n  case offset => exact x + y",
    "⟨?checked, ?offset⟩\nwhere finally\n  case offset => exact x + y\n  case checked => exact trivial",
    "by\n  refine ⟨?offset, x + y⟩\n  · exact trivial",
    "by\n  refine ⟨?offset, ?fee⟩\n  case offset => exact trivial\n  case fee => exact x + y",
    "by\n  refine ⟨?offset, ?fee⟩\n  case fee => exact x + y\n  case offset => exact trivial",
    "by\n  refine' ⟨?offset, ?fee⟩\n  case offset => exact trivial\n  case fee => exact x + y",
    "by\n  have _ : True := by\n    refine ?offset\n    case offset => exact trivial\n  exact ⟨trivial, x + y⟩",
    "by\n  have _ : True ∧ True := by\n    refine ⟨?first,?offset⟩\n    case first | offset => exact trivial\n  exact ⟨trivial, x + y⟩",
    "by\n  have _ : (offset : Nat) → offset = offset := by intro n; rfl\n  exact ⟨trivial, x + y⟩",
    "by\n  have _ : ∃ offset : Nat, offset = y := ⟨y, rfl⟩\n  exact ⟨trivial, x + y⟩",
    "by\n  have _ : ∀ offset : Nat, offset = offset := by intro n; rfl\n  exact ⟨trivial, x + y⟩",
    "⟨(by refine ?offset; case offset => trivial), x + y⟩",
)
OUTER_GOALS = (
    "⟨?offset, x + y + offset⟩\nwhere finally\n  case offset => exact trivial",
    "⟨trivial, ?offset⟩\nwhere finally\n  case offset => exact x + y + offset",
    "⟨?checked, ?offset⟩\nwhere finally\n  case offset => exact x + y + offset\n  case checked => exact trivial",
    "by\n  refine ⟨?offset, ?fee⟩\n  case offset => exact trivial\n  case fee => exact x + y + offset",
    "by\n  refine ⟨?checked, ?offset⟩\n  case offset => exact x + y + offset\n  case checked => exact trivial",
    "by\n  have _ : True := by\n    refine ?offset\n    case offset => let _ := offset; exact trivial\n  exact ⟨trivial, x + y⟩",
    "by\n  have _ : ∀ n : Nat, n ≤ n + offset := by intro n; omega\n  exact ⟨trivial, x + y⟩",
    "by\n  have _ : ∃ amount : Nat, amount = offset := ⟨offset, rfl⟩\n  exact ⟨trivial, x + y⟩",
)
BINS = """set_option linter.unusedVariables false
structure Bin where
  valid : True
  item : Nat
section
variable (offset : Nat)
"""


def tags():
    declarations = []
    calls = []
    for i, body in enumerate(LOCAL_GOALS + OUTER_GOALS):
        declarations.append(f"def pack{i} (x : Nat) (_ok : True) (y : Nat) : Bin := {body}")
        extra = "% " if i >= len(LOCAL_GOALS) else ""
        calls.append(f"def bin{i} : Bin := pack{i} {extra}% ?p %")
    return BINS + "\n".join(declarations + ["end"] + calls) + "\n"


OTHER = """set_option linter.unusedVariables false
section
variable (offset : Nat)
def valueDefault (x : Nat := offset) (proof : True) (y : Nat) : Nat := x + y
def lastDefault (x : Nat) (proof : True) (y : Nat := offset) : Nat := x + y
def proofDefault (x : Nat) (proof : True := by let _ := offset; trivial) (y : Nat) : Nat := x + y
def spelling (x : Nat) (p : ∀ offset : Nat, offset = offset := by intro n; rfl) (y : Nat) : Nat := x + y
def labelDefault (x : Nat) (p : True := by refine ?offset; case offset => trivial) (y : Nat) : Nat := x + y
def useArrow (x : Nat) (p : True) : (offset : Nat) → Nat := fun offset => offset + x
def useLet (x : Nat) (_h : let offset := 1; offset = offset) (y : Nat) : Nat := x + y
def useLet2 (x : Nat) (_h : let offset := offset; offset = offset) (y : Nat) : Nat := x + y
def onProof (x : Nat) (proof : True) (y : Nat) : Nat := by
  have test : ∀ n : Nat, n = n := by
    intro offset
    rfl
  exact x+y
def onPattern (x : Nat) (proof : True) (y : Nat) : Nat := by
  obtain ⟨offset, _⟩ := (x, y)
  exact offset + y
def onInput (x : Nat) (proof : True) (y : Nat) : Nat := by
  exact x + y + offset
end
def q1 : Nat := valueDefault % % ?p %
def q2 : Nat := lastDefault % % ?p %
def q3 : Nat := proofDefault % ?p %
def q4 : Nat := spelling % ?p %
def q5 : Nat := labelDefault % ?p %
def q6 : Nat := useArrow % ?p %
def q7 : Nat := useLet % ?p %
def q8 : Nat := useLet2 % % ?p %
def q9 : Nat := onProof % ?p %
def q10 : Nat := onPattern % ?p %
def q11 : Nat := onInput % % ?p %
"""


PATTERNS = """set_option linter.unusedVariables false
section
variable (offset : Nat)
def arm1 (x : Nat) (_p : True) (y : Nat) : Nat := by
  cases x
  case zero => exact y
  case succ offset => exact offset + y
def arm2 (x : Nat) (_p : True) (y : Nat) : Nat := by
  cases x
  case zero => exact offset + y
  case succ offset => exact offset + y
def arm3 (x : Nat) (_p : True) (y : Nat) : Nat := by
  cases x
  case succ offset => exact offset + y
  case zero => exact offset + y
def arm4 (x : Nat) (_p : True) (y : Nat) : Nat := by
  cases x
  next => exact y
  next offset => exact offset + y
def arm5 (x : Nat) (_p : True) (y : Nat) : Nat := by
  cases x with
  | zero => exact y
  | succ offset => exact offset + y
def arm6 (x : Nat) (_p : True) (y : Nat) : Nat := by
  cases x with
  | zero => exact y
  | succ =>
    rename_i offset
    exact offset + y
def arm7 (x : Nat) (_p : True) (y : Nat) : Nat := by
  rcases (x,y) with ⟨offset, b⟩
  exact offset + b
def arm8 (x : Nat) (_p : True) (y : Nat) : Nat := by
  obtain ⟨offset, b⟩ := (x,y)
  exact offset + b
def arm9 (x : Nat) (_p : True) (y : Nat) : Nat := by
  obtain ⟨offset, b⟩ := (x,offset)
  exact offset + b + y
def arm10 (x : Nat) (_p : True) (y : Nat) : Nat := by
  let offset := x
  exact offset + y
def arm11 (x : Nat) (_p : True) (y : Nat) : Nat := by
  have : ∀ n : Nat, n = n := by
    intro offset
    rfl
  exact x + y + offset
def arm12 (x : Nat) (_p : True) (y : Nat) : Nat := by
  have : ∀ n : Nat, n = n := by intro offset; rfl
  exact x + y + offset
end
def probearm1 : Nat := arm1 % ?p %
def probearm2 : Nat := arm2 % % ?p %
def probearm3 : Nat := arm3 % % ?p %
def probearm4 : Nat := arm4 % ?p %
def probearm5 : Nat := arm5 % ?p %
def probearm6 : Nat := arm6 % ?p %
def probearm7 : Nat := arm7 % ?p %
def probearm8 : Nat := arm8 % ?p %
def probearm9 : Nat := arm9 % % ?p %
def probearm10 : Nat := arm10 % ?p %
def probearm11 : Nat := arm11 % % ?p %
def probearm12 : Nat := arm12 % % ?p %
"""


def combined():
    return domains() + tags() + OTHER + PATTERNS


RECEIPT = """structure Invoice where
  checked : True
  charge : Nat
section
variable (fee : Nat)
def prepare (price : Nat) (_ok : ∀ fee : Nat, fee = fee) (extra : Nat) : Invoice :=
  ⟨?fee, price + extra⟩
where finally
  case fee => exact trivial
def raised (price : Nat) (_ok : ∀ fee : Nat, fee = fee) (extra : Nat) : Invoice :=
  ⟨?valid, ?fee⟩
where finally
  case fee => exact price + extra + fee
  case valid => exact trivial
end
"""
USES = """def adjusted : Invoice := prepare 5 ?p %
def priority : Invoice := raised 4 2 ?p %
"""
PROOFS = ("sorry", "(let proofMarker : Nat := 0; sorry)")


class DomainInputs(unittest.TestCase):
    def check_positions(self, read):
        assert_inputs(self, read, combined(), 228, 92)

    def test_positions(self):
        self.check_positions(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_positions_compiler(self):
        self.check_positions(evaluate)

    def check_names(self, read):
        renamed = (
            RECEIPT.replace("∀ fee : Nat, fee = fee", "∀ n : Nat, n = n")
            .replace("?fee", "?adjustment")
            .replace("case fee", "case adjustment")
        )
        previous = None
        for header, proof in [(RECEIPT, PROOFS[0]), (renamed, PROOFS[1]), (RECEIPT, PROOFS[1])]:
            code, expected = exercise(header + USES, proof)
            report = read(code, previous)
            self.assertEqual(errors(report), expected)
            for kind in ("json", "html", "text", "sarif", "markdown"):
                self.assertNotIn("proofMarker", render(report, kind))
            if previous:
                self.assertEqual(report["score"], previous["score"])
                self.assertTrue(gate(report, fail_on="error")["passed"])
                self.assertEqual(report["comparison"]["new"], 0)
            previous = report
        fixed = (RECEIPT + USES).replace("%", "3")
        clear = read(fixed.replace("?p", PROOFS[1]), previous)
        self.assertEqual(clear["comparison"]["resolved"], 2)
        self.assertEqual(errors(clear), [])
        guarded = fixed.replace("?p", "(by intro n; rfl)")
        guarded += "#guard adjusted.charge == 8\n#guard priority.charge == 9\n"
        valid = read(guarded)
        self.assertEqual(errors(valid), [])
        self.assertEqual(valid["summary"]["checks"], 2)

    def test_renamed(self):
        self.check_names(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_renamed_compiler(self):
        self.check_names(evaluate)

    def test_import(self):
        for proof in PROOFS:
            code, expected = exercise("import Invoice\n" + USES, proof)
            report = assess({"Invoice.lean": RECEIPT, "Client.lean": code})
            self.assertEqual(errors(report), expected)
            self.assertNotIn("proofMarker", json.dumps(report))

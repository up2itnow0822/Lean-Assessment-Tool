"""Each body uses zero, one or two parameters from its surrounding section."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import assert_inputs, errors, exercise
from .test_recursive_blocks import source

ONE_TYPES = (
    "(zone : Nat) → Nat",
    "∀ zone : Nat, Nat",
    "∀ (zone : Nat), Nat",
    "(leg : Nat) → Nat",
    "∀ yard : Nat, Nat",
    "Nat → Nat",
)
ONE_TERMS = (
    (0, "fun zone => x + zone"),
    (0, "fun leg => x + leg"),
    (1, "fun leg => x + zone + leg"),
    (1, "fun leg => x + yard + leg"),
    (2, "fun leg => x + zone + yard + leg"),
    (0, "by intro zone; exact x + zone"),
    (1, "by intro leg; exact x + zone + leg"),
    (1, "fun leg => let zone := zone + leg; x + zone"),
    (0, "fun leg => let zone := leg; x + zone"),
    (2, "fun leg => let middle := zone + yard; x + middle + leg"),
    (1, "fun | 0 => zone + x | k+1 => k + x"),
    (0, "fun | 0 => x | zone+1 => zone + x"),
)
TWO_TYPES = (
    "(zone : Nat) → (yard : Nat) → Nat",
    "∀ zone yard : Nat, Nat",
    "∀ (yard : Nat) (zone : Nat), Nat",
    "∀ zone : Nat, (yard : Nat) → Nat",
    "(yard : Nat) → ∀ zone : Nat, Nat",
    "Nat → Nat → Nat",
)
TWO_TERMS = (
    (0, "fun zone yard => x + zone + yard"),
    (0, "fun leg span => x + leg + span"),
    (1, "fun zone leg => x + zone + leg + yard"),
    (1, "fun leg yard => x + leg + zone + yard"),
    (2, "fun leg span => x + leg + span + yard + zone"),
    (0, "by intro zone yard; exact x + zone + yard"),
    (2, "by intro leg span; exact x + leg + span + zone + yard"),
    (1, "fun leg => fun zone => x + zone + leg + yard"),
)
HEADER = """set_option linter.unusedVariables false
section
variable (zone yard : Nat)
"""


def arrows():
    declarations = []
    calls = []
    for arity, types, terms in [(1, ONE_TYPES, ONE_TERMS), (2, TWO_TYPES, TWO_TERMS)]:
        for typ in types:
            for captured, body in terms:
                i = len(declarations)
                declarations.append(f"def route{i} (x : Nat) (_ok : True) : {typ} := {body}")
                before = "% " * (captured + 1)
                after = " %" * arity
                calls.append(f"def order{i} : Nat := route{i} {before}?p{after}")
    return HEADER + "\n".join(declarations + ["end"] + calls) + "\n"


DEPENDENCIES = """set_option linter.unusedVariables false
section
variable (zone yard : Nat)
def batch (x : Nat) (_ok : True) : (zone : Nat) → Fin (zone + 1) → Nat :=
  fun count step => x + count + step.val
def batchFree (x : Nat) (_ok : True) : (zone : Nat) → Fin (zone + 1) → Nat :=
  fun count step => x + zone + count + step.val
def scaled (x : Nat) (_ok : True) : (zone : Nat) → Fin (yard + 1) → Nat :=
  fun count step => x + zone + count + step.val
def zoned (x : Nat) (_ok : True) : ∀ zone : Fin (zone + 1), Nat :=
  fun step => x + step.val
def segment (x : Nat) (_ok : True) : ∀ (zone : Nat), Fin (zone + 1) → Nat :=
  fun count step => x + zone + count + step.val
def inferred (x : Nat) (_ok : True) : {zone : Nat} → Fin (zone + 1) → Nat :=
  fun {count} step => x + zone + count + step.val
def grouped (x : Nat) (_ok : True) : {zone : Nat} → Fin (zone + 1) → Nat :=
  fun {zone} step => x + zone + step.val
def paired (x : Nat) : (zone : Nat) → True → Nat :=
  fun step _ => x + zone + step
def both (x : Nat) : (zone : Nat) → True → (yard : Nat) → Nat :=
  fun a _ b => x + a + b + zone + yard
def mixed (x : Nat) : (zone : Nat) → True → (yard : Nat) → Nat :=
  fun zone _ b => x + zone + b + yard
def member (x : Nat) (_ok : True) : (zone : Nat) → Nat
  | 0 => x + zone
  | m + 1 => x + m
def inside (x : Nat) (_ok : True) : (zone : Nat) → Nat
  | 0 => x
  | zone + 1 => x + zone
end

def b1 : Nat := batch % ?p % %
def b2 : Nat := batchFree % % ?p % %
def b3 : Nat := scaled % % % ?p % %
def b4 : Nat := zoned % % ?p %
def b5 : Nat := segment % % ?p % %
def b6 : Nat := @inferred % % ?p % %
def b7 : Nat := @grouped % ?p % %
def b8 : Nat := paired % % % ?p
def b9 : Nat := both % % % % ?p %
def b10 : Nat := mixed % % % ?p %
def b11 : Nat := member % % ?p %
def b12 : Nat := inside % ?p %
"""

DISTANCES = """section
variable (zone : Nat)
/-- Add travel through the next zone. -/
def delivery (x : Nat) (_ok : True) : (zone : Nat) → Nat :=
  fun hops => x + zone + hops
/-- Count only the distance to the next stop. -/
def drive (x : Nat) (_ok : True) : ∀ zone : Nat, Nat :=
  fun zone => x + zone
end
"""
CALLS = """/-- Give the total route distance. -/
def distance : Nat := delivery 3 % ?p 1
/-- Give the distance to the next stop. -/
def nextStop : Nat := drive 4 ?p %
"""


class ReturnInputs(unittest.TestCase):
    def test_arrow_scopes(self):
        assert_inputs(self, source, arrows() + DEPENDENCIES, 427, 132)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_arrow_scopes_compiler(self):
        assert_inputs(self, evaluate, arrows() + DEPENDENCIES, 427, 132)

    def check_rename(self, read):
        renamed = DISTANCES.replace("(zone : Nat) →", "(leg : Nat) →").replace("∀ zone", "∀ leg")
        before = None
        for header in (renamed, DISTANCES):
            code, expected = exercise(header + CALLS, "(let proofOnlyText := 1; sorry)")
            report = read(code, before)
            self.assertEqual(errors(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(gate(report, fail_on="error")["passed"], before is not None)
            for kind in ("json", "text", "html", "markdown", "sarif"):
                self.assertNotIn("proofOnlyText", render(report, kind))
            if before:
                self.assertEqual(report["score"], before["score"])
                self.assertEqual(report["comparison"]["retained"], 2)
            before = report
        fixed = DISTANCES + CALLS.replace("%", "4")
        improved = read(fixed.replace("?p", "sorry"), before)
        self.assertEqual(improved["comparison"]["resolved"], 2)
        self.assertEqual(improved["findings"], [])
        self.assertEqual(improved["score"]["overall"], 100)
        executable = fixed.replace("?p", "trivial") + "#guard distance == 8\n#guard nextStop == 8\n"
        checked = read(executable)
        self.assertEqual(checked["summary"]["checks"], 2)
        self.assertEqual(checked["findings"], [])

    def test_rename(self):
        self.check_rename(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_rename_compiler(self):
        self.check_rename(evaluate)

    def test_import(self):
        code, positions = exercise("import Routes\n" + CALLS, "(let proofOnlyText := 1; sorry)")
        report = assess({"Routes.lean": DISTANCES, "Use.lean": code})
        self.assertEqual(errors(report), positions)
        self.assertNotIn("proofOnlyText", json.dumps(report))

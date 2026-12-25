"""A pipeline can turn a proof into the data used by a calculation."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations

KNOWN = """def amount : Nat :=
  let process := fun (_ : True) => 8
  3 + ((by trivial) |> process)
#guard amount == 11
"""
PROOF = "by let _voucherMark := 8; exact sorry"

INVOICES = """set_option linter.unusedVariables false
def faceValue (_ : True) := 8
def faceCount (_ : Nat) := 8
def addValue (n : Nat) (_ : True) := n
def addCount (n : Nat) (_ : Nat) := n
structure Daily where
  value : True → Nat
  count : Nat → Nat

def calculated (d : Daily) :=
  let p := fun (_ : True) => 8
  let q := fun (_ : Nat) => 8
  let v := faceValue
  let w := faceCount
  let f := addValue 8
  let g := addCount 8
  3 + ((by let _voucherMark := 1; exact sorry) |> p)
    + ((by exact sorry) |> q)
    + (((by let _voucherMark := 2; exact sorry) |> v))
    + (((by exact sorry) |> w))
    + ((by let _voucherMark := 3; exact sorry) |> f)
    + ((by exact sorry) |> g)
    + ((by let _voucherMark := 4; exact sorry) |> d.value)
    + ((by exact sorry) |> d.count)

section
variable (fee : True → Nat) (price : Nat → Nat)
def subtotal := ((by let _voucherMark := 5; exact sorry) |> fee) + 3
def tax := ((by exact sorry) |> price) + 3
def amount := (1 : Nat) + (((by let _voucherMark := 6; exact sorry) |> fee))
def fees := (1 : Nat) + (((by exact sorry) |> price))
end
#guard subtotal (fun _ => 8) == 11
#guard amount (fun _ => 8) == 9
"""

RECORD = """module
public structure Daily where
  value : True → Nat
  count : Nat → Nat
"""

CLIENT = """import Totals
def bill (d : Daily) :=
  (3 : Nat) + ((by let _voucherMark := 4; exact sorry) |> d.value)
    + ((by exact sorry) |> d.count)
"""


def scan(text, baseline=None):
    return assess({"Invoice.lean": text}, baseline=baseline)


def holes(text):
    return [
        (i, line.index("sorry") + 1)
        for i, line in enumerate(text.splitlines(), 1)
        if "by exact sorry" in line
    ]


class PipelineArguments(unittest.TestCase):
    def private(self, report):
        for kind in ("json", "html", "markdown", "sarif", "text"):
            self.assertNotIn("_voucherMark", render(report, kind))

    def check_changes(self, reader):
        initial = reader(KNOWN)
        for replacement in (PROOF, PROOF.replace("sorry", "True.intro")):
            report = reader(KNOWN.replace("by trivial", replacement), baseline=initial)
            self.assertEqual(locations(report), [])
            self.assertEqual(report["score"], initial["score"])
            self.assertTrue(gate(report, fail_on="error")["passed"])
            self.assertEqual(report["summary"]["checks"], 1)
            self.assertEqual(report["summary"]["embedded_excluded"], 1)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["comparison"]["new"], 0)
            self.assertEqual(report["comparison"]["resolved"], 0)
            self.private(report)

    def check_cases(self, reader):
        report = reader(INVOICES)
        self.assertEqual(len(holes(INVOICES)), 6)
        self.assertEqual(locations(report), holes(INVOICES))
        self.assertFalse(gate(report, fail_on="error")["passed"])
        self.assertEqual(report["summary"]["checks"], 2)
        self.assertEqual(report["summary"]["embedded_excluded"], 6)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.private(report)

    def test_source(self):
        self.check_changes(scan)
        self.check_cases(scan)

    def test_project(self):
        sources = {"Client.lean": CLIENT, "Totals.lean": RECORD}
        for files in (sources, dict(reversed(sources.items()))):
            report = assess(files)
            self.assertEqual(locations(report), holes(CLIENT))
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.private(report)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_changes(evaluate)
        self.check_cases(evaluate)

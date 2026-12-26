"""Expected inputs follow their owner through wrappers, fields and shadowing."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_inputs import (
    HEADER,
    OK,
    PROOF,
    SENSITIVE_PROOF,
    SENSITIVE_VALUE,
    VALUE,
    examples,
)
from tests.test_signature_order import locations, references

START = (
    HEADER
    + """def weight (b : Option Batch) := (b.map Batch.size).getD 0
def fromReceipt (p : Accepted) : Option Batch := some ⟨p.count, p.valid⟩
def via (f : Nat → Batch) := (f 0).size
structure Shelf where
  batches : List (Option Batch)
structure Container where
  pair : Unit × Batch
structure Seal where
  approval : Subtype (fun _ : True => True)
  weight : Nat
structure Tray where
  samples : Vector Batch 1
"""
)


def wrapped():
    for expr in (
        "some T",
        ".some T",
        "Option.some T",
        "_root_.Option.some T",
        "some (val := T)",
        "pure T",
        "do return T",
        "some <| T",
        "some (if true then T else acquire 0)",
        "some (by exact T)",
        "some (let n := V; ⟨n, P⟩)",
        "some (match acquire 2 with | _ => T)",
        "some { size := V, ready := P }",
        "some (id T)",
    ):
        yield expr, "Option Batch", ".map Batch.size |>.getD 0"
        yield "weight (" + expr + ")", "Nat", ""
    for expr in ("issue <| T", "T |> issue", "id (issue T)", "by exact issue T"):
        yield expr, "Accepted", ".count"
    yield "(fun b : Batch => b.size) T", "Nat", ""
    yield "via (fun _ => T)", "Nat", ""
    yield "sizes [if true then T else acquire 0]", "Nat", ""
    yield "sizes [id T]", "Nat", ""
    for expr in ("⟨[some T]⟩", "{ batches := [.some T] }", ".mk [some T]", "Shelf.mk [some T]"):
        yield expr, "Shelf", ".batches.map weight |>.sum"
    yield "⟨((), T)⟩", "Container", ".pair.2.size"
    yield "((), T, ())", "Unit × Batch × Unit", ".2.1.size"
    yield "((), (), T)", "Unit × Unit × Batch", ".2.2.size"
    yield "((), (), T)", "Prod Unit (Prod Unit Batch)", ".2.2.size"
    yield "(T, ())", "Prod Batch Unit", ".1.size"
    yield "[((), (), T)]", "List (Unit × Unit × Batch)", ".map (fun p => p.2.2.size) |>.sum"
    yield "{pair := ((), T)}", "Container", ".pair.2.size"
    yield "⟨#v[T]⟩", "Tray", ".samples.toList.map amount |>.sum"
    yield "⟨⟨P, P⟩, V⟩", "Seal", ".weight"
    yield "{approval := ⟨P, P⟩, weight := V}", "Seal", ".weight"
    for f in (
        "some := fromReceipt",
        "some : Accepted → Option Batch := fromReceipt",
        "some := fun (p : Accepted) => fromReceipt p",
    ):
        yield "let " + f + "; some ⟨P, V⟩", "Option Batch", ".map Batch.size |>.getD 0"


def inputs(value, proof, checks=False):
    return examples(value, proof, checks, header=START, cases=wrapped)


class NestedRecords(unittest.TestCase):
    def check_reader(self, read):
        draft, expected = inputs(VALUE, PROOF)
        dirty = read(draft)
        self.assertEqual(locations(dirty), expected)
        self.assertFalse(gate(dirty, fail_on="error")["passed"])
        clean = read(inputs("6", OK, True)[0], baseline=dirty)
        self.assertEqual(clean["summary"]["checks"], len(expected))
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        self.assertEqual(
            len([f for f in clean["comparison"]["resolved_findings"] if f["rule"] == "COR001"]),
            len(expected),
        )
        private = read(inputs("6", SENSITIVE_PROOF, True)[0])
        self.assertEqual(private["score"]["dimensions"], clean["score"]["dimensions"])
        self.assertEqual(private["summary"]["checks"], len(expected))
        for report in (dirty, private):
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertFalse(any("accountID" in refs for refs in references(report).values()))
            for fmt in ("text", "markdown", "json", "html", "sarif"):
                self.assertNotIn("_privateEntry", render(report, fmt))
        data, expected = inputs(SENSITIVE_VALUE, OK, True)
        public = read(data)
        found = [(f["line"], f["column"]) for f in public["findings"] if f["rule"] == "SEC004"]
        self.assertEqual(found, expected)
        self.assertEqual(locations(public), [])
        self.assertFalse(gate(public, thresholds={"security": 100})["passed"])

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)

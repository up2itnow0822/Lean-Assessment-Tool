"""Proof terms belong to the binding and the tactic that elaborated them."""

from __future__ import annotations

import json
import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_direct_inputs import errors, exercise
from .test_recursive_blocks import source

CARGO = """structure Port where
  usable : True
  number : Nat
def primary : Port := ⟨?p, ?_⟩
where finally
  · exact %
def deferred : Port := Port.mk ?_ (usable := ?p)
where finally
  · exact %
def inLocal : Port :=
  let saved : Port := ⟨?p, 6⟩
  ⟨saved.usable, ?_⟩
where finally
  · exact %
def refined : Port := by
  refine ⟨?p, ?_⟩
  · exact %
def reordered : Port := by
  refine Port.mk ?_ (usable := ?p)
  · exact %
def keepFirst : Port := by
  refine ⟨?_, (by refine ?_; exact %)⟩
  · exact ?p
def keepLast : Port :=
  let n : Nat := by
    refine ?_
    exact %
  ⟨?_, n⟩
where finally
  · exact ?p
def nestedBoth : Port := by
  refine' ⟨(by refine ?_; exact ?p), _⟩
  · exact %
def nestedBothNamed : Port := by
  refine' Port.mk _ (usable := (by refine' _; exact ?p))
  · exact %
def withBraces : Port := ⟨by { refine ?_; exact ?p }, ?_⟩
where finally
  · exact %
def separateLines : Port :=
  ⟨by
    refine ?_
    exact ?p,
  ?_⟩
where finally
  · exact %
"""


def shipment(size: int, kind: str) -> str:
    """Construct same-scope receiver calls, with other binds and data as controls."""
    definitions = ["/-- Sum the active entries. -/", f"def total{kind} : Nat :="]
    calls = []
    for i in range(1, size + 1):
        if kind == "Helpers":
            definitions.append(f"  let count{i} (n : Nat) (ok : True) := n")
            calls.append(f"count{i} % (ok := ?p)")
        else:
            definitions.append(f"  let item{i} : List Nat := [{i}]")
            if kind == "Mixed":
                definitions.append(f"  let _ := {i}")
            calls.append(f"item{i}.head ?p")
    return "\n".join(definitions) + "\n  " + " +\n  ".join(calls) + "\n"


def batches(size: int) -> str:
    return "set_option linter.unusedVariables false\n" + "\n".join(
        shipment(size, kind) for kind in ("Lists", "Helpers", "Mixed")
    )


def rebound(size: int) -> str:
    """The right-hand side uses the old binding, the result uses the new one."""
    names = [f"slot{i}" for i in range(size)]
    return "\n".join(
        [
            "set_option linter.unusedVariables false",
            "def collected : Nat :=",
            *(f"  let {name} (ok : True) (k : Nat) := k" for name in names),
            *(f"  let {name} := {name} ?p %" for name in names),
            "  " + " +\n  ".join(names),
            "def entries : Nat :=",
            *(f"  let {name} : List Nat := [1]" for name in names),
            *(f"  let {name} : Nat := {name}.head ?p" for name in names),
            "  " + " +\n  ".join(names),
        ]
    )


def actions(size: int) -> str:
    """A receiver in a nested branch must expire on return to the parent."""
    lines = [
        "structure Box where",
        "  value : Nat",
        "def Box.head (box : Box) (delta : Nat) := box.value + delta",
        "def collect (box : Box) : IO Nat := do",
    ]
    for i in range(size):
        lines.extend(
            [
                f"  let items{i} : List Nat := [{i}]",
                f"  if items{i}.length > 0 then",
                f"    let box : List Nat := items{i}",
                f"    IO.println (box.head ?p + items{i}.head ?p)",
                "  IO.println (box.head %)",
            ]
        )
    return "\n".join([*lines, "  return 2", ""])


class CallOwnership(unittest.TestCase):
    def check_locations(self, read, text, count, proofs):
        baseline = None
        for proof in proofs:
            code, expected = exercise(text, proof)
            self.assertEqual(len(expected), count)
            report = read(code, baseline)
            self.assertEqual(errors(report), expected)
            self.assertNotIn("proofMarker", json.dumps(report))
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            if baseline:
                self.assertEqual(baseline["score"], report["score"])
                self.assertEqual(report["comparison"]["new"], 0)
                self.assertEqual(report["comparison"]["resolved"], 0)
                self.assertTrue(gate(report, fail_on="error")["passed"])
            baseline = report

    def check_tactics(self, read):
        variants = ("trivial", "(by refine ?_; exact trivial)", "(by refine ?_; exact sorry)")
        self.check_locations(read, CARGO, 11, variants)

    def test_nested_tactics(self):
        self.check_tactics(source)

    def test_many_locals(self):
        proof = "(let proofMarker : Nat := 0; sorry)"
        for size in (8, 12, 64, 160, 640):
            with self.subTest(bindings=size):
                self.check_locations(source, batches(size), size, ("sorry", proof))

    def test_rebinding(self):
        self.check_locations(
            source, rebound(128), 128, ("sorry", "(let proofMarker : Nat := 7; sorry)")
        )

    def test_statements(self):
        self.check_locations(
            source, actions(128), 128, ("sorry", "(let proofMarker : Nat := 7; sorry)")
        )

    def test_proof_only_change_in_every_export(self):
        for size, score, rules in ((12, 100, []), (32, 99, ["CLR004"])):
            with self.subTest(bindings=size):
                text = shipment(size, "Lists")
                reviewed = source(text.replace("?p", "sorry"))
                code = text.replace("?p", "(let proofMarker : Nat := 0; sorry)")
                result = source(code, reviewed)
                self.assertEqual(result["score"], reviewed["score"])
                self.assertEqual(result["score"]["overall"], score)
                self.assertEqual([f["rule"] for f in result["findings"]], rules)
                self.assertTrue(gate(result, fail_on="info")["passed"])
                for kind in ("text", "json", "html", "markdown", "sarif"):
                    self.assertNotIn("proofMarker", render(result, kind))

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_compiler(self):
        self.check_tactics(evaluate)
        self.check_locations(
            evaluate,
            batches(32) + rebound(64) + "\n" + actions(32),
            128,
            ("sorry", "(let proofMarker : Nat := 0; sorry)"),
        )

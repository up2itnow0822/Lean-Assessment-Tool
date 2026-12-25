"""Local aliases stop at the end of their type, even inside a binding."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.policy import Policy
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

ORIGINAL = """abbrev Clear := Nat
def invoice (amount : Nat) : Nat :=
  let f : let Units := Nat; let Clear := True; Units → Clear → Nat := fun a _ => a
  let x : Clear := (by exact 0)
  let pending : Nat := by exact sorry
  f amount True.intro + x + pending
"""

COHESION = """abbrev Price := Nat
abbrev Clear := True
def invoice (amount : Price) : Nat :=
  let f : let Units := Nat; let Clear := Nat; Units → Clear → Nat := fun a _ => a
  let _x : Clear := by trivial
  f amount 3
#guard invoice 9 == 9
"""

SIGNATURES = (
    "let Units := Nat; let Clear := INNER; Units → Clear → Nat",
    "Nat → let Clear : Sort _ := INNER; Clear → Nat",
    "let Units := Nat; have Clear := INNER; Units → Clear → Nat",
)
STATEMENTS = (
    "let pending : Clear := (TERM)\n  total",
    "let submit := fun (_ : Clear) => total\n  submit (TERM)",
    "let price := show Clear from TERM\n  total",
)
BINDINGS = (
    """let Clear : TYPE := fun n _ =>
    let pending : Clear := TERM
    n + 1
  Clear amount True.intro""",
    """have Clear : TYPE := fun n _ =>
    let pending : Clear := TERM
    n + 1
  Clear amount True.intro""",
    """Id.run do
    let Clear : TYPE ← pure (fun n _ =>
      let pending : Clear := TERM
      n + 1)
    return Clear amount True.intro""",
)


def statement(i, inner, arg):
    if i < 3:
        typ = SIGNATURES[i].replace("INNER", inner)
        return (
            f"let charge : {typ} := fun n _ => n + 1\n"
            f"  let total := charge amount {arg}\n"
            f"  {STATEMENTS[i]}"
        )
    # The local function is unavailable in its own initializer.
    typ = "let U := Nat; let Paid := True; U → Paid → Nat"
    return BINDINGS[i - 3].replace("TYPE", typ)


def inputs(datum, repaired):
    if datum:
        term = "by exact 2" if repaired else "by exact sorry"
        return "Nat", "True", "True.intro", term
    ending = "True.intro" if repaired else "sorry"
    return "True", "Nat", "5", f"by let _proofStep := 8; exact {ending}"


def invoices(repaired):
    lines = ["set_option linter.unusedVariables false"]
    links = {}
    errors = []
    for datum in (True, False):
        outer, inner, arg, term = inputs(datum, repaired)
        for i in range(6):
            tag = ("Price" if datum else "Receipt") + str(i)
            lines.append(f"namespace {tag}")
            local = i == 1
            if not local:
                lines.append(f"abbrev Clear := {outer}")
            lines.append("def invoice (amount : Nat) : Nat :=")
            if local:
                lines.append(f"  let Clear := {outer}")
            body = statement(i, inner, arg)
            lines.extend(("  " + body.replace("TERM", term)).splitlines())
            lines.extend(("#guard invoice 4 == 5", f"end {tag}"))
            if datum and not local:
                links[f"{tag}.invoice"] = [f"{tag}.Clear"]
    for n, line in enumerate(lines, 1):
        if "sorry" in line and "_proofStep" not in line:
            errors.append((n, line.index("sorry") + 1))
    return "\n".join(lines) + "\n", errors, links


def scan(code, baseline=None, policy=None):
    return assess({"Record.lean": code}, baseline=baseline, policy=policy)


class LocalTypeBoundaries(unittest.TestCase):
    def check_baseline(self, reader):
        initial = reader(ORIGINAL)
        self.assertEqual(locations(initial), [(5, 33)])
        edited = reader(ORIGINAL.replace("exact 0", "exact sorry"), baseline=initial)
        errors = [
            (f["line"], f["column"], f["state"])
            for f in edited["findings"]
            if f["severity"] == "error"
        ]
        self.assertEqual(errors, [(4, 30, "new"), (5, 33, "retained")])
        self.assertFalse(gate(edited, fail_on="error")["passed"])

    def check_cohesion(self, reader):
        value = COHESION.replace("Clear := True", "Clear := Nat").replace("by trivial", "4")
        for text in (COHESION, value):
            report = reader(text, policy=Policy(dependencies=1))
            expected = ["Price"] if text == COHESION else ["Clear", "Price"]
            self.assertEqual(references(report)["invoice"], expected)
            self.assertEqual(report["summary"]["checks"], 1)
            self.assertEqual(locations(report), [])
            result = gate(report, thresholds={"cohesion": 100})
            self.assertEqual(result["passed"], text == COHESION)

    def check_reader(self, reader):
        self.check_cohesion(reader)
        for repaired in (False, True):
            code, expected, links = invoices(repaired)
            report = reader(code)
            self.assertEqual(locations(report), expected)
            self.assertEqual({k: v for k, v in references(report).items() if v}, links)
            self.assertNotIn("_proofStep", json.dumps(report))
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], 12)
            self.assertEqual(gate(report, fail_on="error")["passed"], repaired)

    def test_source(self):
        self.check_reader(scan)
        self.check_baseline(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)
        self.check_baseline(evaluate)

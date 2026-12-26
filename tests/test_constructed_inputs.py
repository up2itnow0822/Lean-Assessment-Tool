"""The parameter type supplies the roles inside an anonymous constructor."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

HEADER = """def archiveNumber : Nat := 42
structure Ticket where
  allowed : True
  count : Nat
structure Receipt where
  count : Nat
  allowed : True
def travel (t : Ticket) := t.count + 1
def issue (t : Receipt) := t.count + 1
def seat (n : Nat) (t : Fin (n + 1)) := t.val + 1
def junior (t : {n : Nat // n < 8}) := t.val + 1
def child (t : Subtype (fun n : Nat => n < 8)) := t.val + 1
def group {n : Nat} (i : Fin n) := i.val + 1
"""
VALUE = "(by exact sorry)"
PROOF = "(let _ledgerEntry := archiveNumber; sorry)"


def tickets():
    lines: list[str] = [*HEADER.splitlines()]
    cases = (
        "travel ⟨P, V⟩",
        "travel (t := ⟨P, V⟩)",
        "travel {count := V, allowed := P}",
        "issue ⟨V, P⟩",
        "issue (t := {allowed := P, count := V})",
        "seat 7 ⟨V, P⟩",
        "seat (t := ⟨V, P⟩) (n := 7)",
        "junior ⟨V, P⟩",
        "child ⟨V, P⟩",
        "@group 8 ⟨V, P⟩",
        "group (n := 8) ⟨V, P⟩",
    )
    expected = []
    checks = []
    for i, call in enumerate(cases):
        rhs = call.replace("V", VALUE).replace("P", PROOF)
        lines.append(f"def ride{i} : Nat := {rhs}")
        lines.append(f"def line{i} (k : Fin ({rhs})) := k.val")
        for row in (len(lines) - 1, len(lines)):
            expected.append((row, lines[row - 1].index(VALUE) + VALUE.index("sorry") + 1))
        checks.extend((f"#guard ride{i} == 5", f"#guard line{i} ⟨2, by decide⟩ == 2"))
    draft = "\n".join(lines) + "\n"
    fixed = draft.replace(VALUE, "4").replace(PROOF, "(by decide)")
    return draft, expected, fixed + "\n".join(checks) + "\n"


class ConstructedInputs(unittest.TestCase):
    def verify(self, read):
        draft, expected, fixed = tickets()
        before = read(fixed)
        self.assertEqual(locations(before), [])
        self.assertEqual(before["summary"]["checks"], len(expected))
        self.assertEqual(before["summary"]["uncertain_regions"], 0)
        after = read(draft, before)
        self.assertEqual(locations(after), expected)
        self.assertEqual(after["summary"]["uncertain_regions"], 0)
        self.assertFalse(gate(after, fail_on="error")["passed"])
        self.assertFalse(any("archiveNumber" in links for links in references(after).values()))
        for kind in ("html", "json", "sarif", "markdown", "text"):
            self.assertNotIn("_ledgerEntry", render(after, kind))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

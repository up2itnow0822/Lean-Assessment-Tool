"""Assess written and inferred families through application and forwarding."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

PREDICATES = (
    ("let Valid (i : Nat) := i = n", "let Test := Valid", "Test n"),
    ("let Valid (i j : Nat) : Prop := i = j", "let Test := Valid n", "Test n"),
    ("let Valid (i j : Nat) := i = j", "let Test := Valid (n + 1)", "Test n"),
    ("let Valid (i j : Nat) : Prop := i = j", "let Test := Valid n n", "Test"),
    ("let Valid (i : Nat) := i = n", "let Test := id Valid", "Test n"),
    ("let Valid (i : Nat) : Prop := i = n", "let Test (j : Nat) := Valid j", "Test n"),
    ("let Valid : Nat → Prop := fun i => i = n", "let Test := Valid", "Test n"),
)
FAMILIES = (
    ("let Valid (_ : Nat) := Nat", "let _k := n", "Valid n"),
    ("let Valid (_ : Nat) := Nat", "let Test := Valid", "Test n"),
    ("let Valid (_ _ : Nat) : Type := Nat", "let Test := Valid n", "Test n"),
    ("let Valid (_ _ : Nat) := Nat", "let Test := Valid n", "Test n"),
    ("let Valid (_ _ : Nat) := Nat", "let Test := Valid n n", "Test"),
    ("let id (_ : Prop) : Type := Nat", "let Valid := id True", "Valid"),
    ("let Valid := fun (_ : Nat) => Nat", "let Test := Valid", "Test n"),
)
OPERANDS = (
    "(show {} from sorry)",
    "(show {} by exact sorry)",
    "(sorry : {})",
    "(by exact sorry : {})",
    "(_root_.id sorry : {})",
)


def examples(proof):
    lines = ["def Valid (_ : Nat) : Prop := True"]
    for index, (first, second, domain) in enumerate(PREDICATES if proof else FAMILIES):
        for position, operand in enumerate(OPERANDS):
            for layout, sep in enumerate(("; ", "\n  ")):
                name = f"run{index}_{position}_{layout}"
                lines.append(f"def {name} (n : Nat) : Nat :=\n  {first}{sep}{second}")
                value = operand.format(domain)
                lines.append(f"  let _h := {value}\n  n" if proof else f"  {value}")
                if proof:
                    lines.append(f"#guard {name} 4 == 4")
    return "\n".join(lines) + "\n"


class FamilyUses(unittest.TestCase):
    def compare(self, reader, proof):
        source = examples(proof)
        report = reader(source)
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        expected = [
            (i, t.index("sorry") + 1, "COR001")
            for i, t in enumerate(source.splitlines(), 1)
            if "sorry" in t and not proof
        ]
        self.assertEqual(actual, expected)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        self.assertEqual(
            [u["name"] for u in report["files"][0]["declarations"] if u["references"]],
            [],
        )

    def test_local_predicates(self):
        self.compare(lambda text: assess({"Uses.lean": text}), True)

    def test_local_families(self):
        self.compare(lambda text: assess({"Uses.lean": text}), False)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_local_predicates_compiler(self):
        self.compare(evaluate, True)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_local_families_compiler(self):
        self.compare(evaluate, False)

"""Multi-file proof boundaries rely only on explicit, in-scope module information."""

import unittest

from lean_assess.engine import assess


def inspect(files: dict[str, str], label: str):
    r = assess(files)
    return next(f for f in r["files"] if f["path"] == label), [
        d for d in r["findings"] if d["path"] == label
    ]


class ImportTests(unittest.TestCase):
    def test_direct_project_predicate(self):
        files = {
            "Domain.lean": "namespace Dispatch\ndef Eligible (n : Nat) : Prop := n > 0\nend Dispatch",
            "Use.lean": "import Domain\nopen Dispatch\ndef ok : Eligible 3 := sorry\ndef broken : Nat := sorry",
        }
        result, findings = inspect(files, "Use.lean")
        self.assertEqual(result["proofs_excluded"], 1)
        self.assertEqual(result["units"], 1)
        self.assertEqual([d["line"] for d in findings if d["rule"] == "COR001"], [4])
        self.assertEqual(assess(files), assess(dict(reversed(files.items()))))

    def test_direct_class_and_namespace(self):
        files = {
            "src/A/Laws.lean": "module\npublic section\nnamespace A\nclass LawfulBox (n : Nat) : Prop where\n  law : n = n\nend A",
            "src/A/Uses.lean": "module\npublic import A.Laws\nnamespace A.Inner\ninstance : LawfulBox 3 := by sorry\nend A.Inner",
        }
        result, findings = inspect(files, "src/A/Uses.lean")
        self.assertEqual(result["proofs_excluded"], 1)
        self.assertFalse(findings)

    def test_data_shadowing_private_and_unrelated_modules(self):
        decl = "def Sample : Prop := True"
        consumer = "def broken : Sample := sorry"
        for base, use in [
            (decl, consumer),
            ("module\n" + decl, "import Base\n" + consumer),
            ("private " + decl, "import Base\n" + consumer),
            (decl, "import Base\nnamespace Local\nstructure Sample where\n  x : Nat\n" + consumer),
        ]:
            _, findings = inspect({"Base.lean": base, "Use.lean": use}, "Use.lean")
            self.assertIn("COR001", [d["rule"] for d in findings])

    def test_proposition_extending_a_property_remains_a_property(self):
        code = (
            "class Good (α : Type) : Prop extends Nonempty α where\ninstance : Good Nat := by sorry"
        )
        r = assess({"Props.lean": code})
        self.assertEqual(r["summary"]["proofs_excluded"], 2)
        self.assertEqual(r["summary"]["findings"], 0)

    def test_scoped_open_does_not_leak(self):
        code = """namespace Proofs
def P : Prop := True
end Proofs
section
open Proofs
def h : P := sorry
end
def P := Nat
def data : P := sorry
"""
        r = assess({"Props.lean": code})
        self.assertEqual([d["line"] for d in r["findings"] if d["rule"] == "COR001"], [9])

    def test_quoted_module_retains_spelling_and_exports_predicates(self):
        for name in ("Tax-Rules", "Shift Rules", "Βάση"):
            with self.subTest(name=name):
                path = f"src/Orders/{name}.lean"
                module = f"Orders.«{name}»"
                files = {
                    path: "def Allowed (n : Nat) : Prop := n > 0",
                    "Use.lean": f"import {module}\ndef ok : Allowed 1 := sorry\ndef broken : Nat := sorry",
                }
                result, findings = inspect(files, "Use.lean")
                self.assertEqual(result["imports"], [{"name": module, "line": 1, "column": 8}])
                self.assertEqual(result["local_imports"], [path])
                self.assertEqual(result["proofs_excluded"], 1)
                self.assertEqual([d["line"] for d in findings if d["rule"] == "COR001"], [3])

    def test_quoted_period_preserves_component_and_ambiguous_aliases_stay_unresolved(self):
        for module, resolved in (
            ("«A.B»", ["lib/A.B.lean"]),
            ("A.B", ["src/A/B.lean"]),
            ("«A/B»", []),
            ("A.«Base»", []),
        ):
            files = {
                "lib/A.B.lean": "def joined := 1",
                "src/A/B.lean": "def separate := 2",
                "src/A/Base.lean": "def viaSrc := 3",
                "lib/A/Base.lean": "def viaLib := 4",
                "Use.lean": f"import {module}\ndef number := 5",
            }
            with self.subTest(module=module):
                result, _ = inspect(files, "Use.lean")
                self.assertEqual(result["local_imports"], resolved)

    def test_duplicate_quoted_imports_share_key_and_keep_source_location(self):
        files = {
            "Orders/Base.lean": "def base := 3",
            "Use.lean": "import Orders.Base\nimport «Orders».«Base»\ndef amount := base",
        }
        result, findings = inspect(files, "Use.lean")
        self.assertEqual(result["local_imports"], ["Orders/Base.lean"])
        duplicates = [d for d in findings if d["rule"] == "CON004"]
        self.assertEqual([(d["line"], d["column"]) for d in duplicates], [(2, 8)])
        self.assertIn("«Orders».«Base»", duplicates[0]["message"])

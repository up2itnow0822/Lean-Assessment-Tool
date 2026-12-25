"""Behavioral checks for the pinned interface and user-defined replacements."""

from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from lean_assess.bundled import packaged
from lean_assess.engine import assess

MODULE = "Cslib.Logics.Modal.Semantics"
DEFS = "Cslib.Foundations.Logic.InferenceSystem.Defs"
EXT = "Cslib.Foundations.Semantics.LTS.Notation"
OPEN = "open scoped Cslib.Logic.InferenceSystem Cslib.Logic.Modal\n"
MATH = "⇓Modal[scene,point ⊨ condition]"
PROOF = f"example : {MATH} := by sorry\n"
DATA = "example : ⇓path := by sorry\n"


def holes(source: str, modules: dict[str, str] | None = None):
    report = assess({"Client.lean": source, **(modules or {})})
    return [
        d["line"]
        for d in report["findings"]
        if d["path"] == "Client.lean" and d["rule"] == "COR001"
    ]


class CSLibScope(unittest.TestCase):
    def test_packaged_interface(self):
        path = Path(__file__).parents[1] / "lean_assess" / "cslib-scope.txt"
        self.assertEqual(
            hashlib.sha256(path.read_bytes()).hexdigest(),
            "6d66947b5e8027c6867665733572b922589869a48b114cad970a78a51d54b458",
        )
        header, *rows = map(json.loads, path.read_text(encoding="utf-8").splitlines())
        self.assertEqual(header[::2], ["cslib-4.38.0-rc2", 351])
        keys = [k for k, *_ in rows]
        self.assertEqual(len(set(keys)), 351)
        self.assertTrue(all(k == "Cslib" or k.startswith("Cslib/") for k in keys))
        self.assertTrue(all(packaged(k) for k in keys))
        self.assertIsNone(packaged("CslibTests/Reduction"))

    def test_a_whole_application_is_required(self):
        source = f"import {MODULE}\n" + OPEN
        for typ, expected in [
            (MATH, []),
            ("¬" + MATH, []),
            (MATH + " ↔ " + MATH, []),
            ("(⇓Modal[scene,point ⊨ (f ⟨1, 2⟩)])", []),
            ("⇓Modal[scene,point]", [3]),
            ("⇓Modal[scene,point ⊨ condition] next", [3]),
            ("⇓(step 5)", [3]),
            ("newKind " + MATH, [3]),
            ("⇓5", [3]),
            ("⇓result", [3]),
        ]:
            with self.subTest(typ=typ):
                self.assertEqual(holes(source + f"example : {typ} := by sorry\n"), expected)

    def test_missing_closed_or_overridden(self):
        source = f"import {MODULE}\n"
        self.assertEqual(holes(OPEN + PROOF), [2])
        self.assertEqual(holes(source + PROOF), [2])
        self.assertEqual(holes(source + OPEN + PROOF + DATA), [4])
        source += OPEN + PROOF + DATA
        for key in (MODULE, DEFS):
            path = key.replace(".", "/") + ".lean"
            modules = {path: "abbrev LocalVersion := Nat\n"}
            self.assertEqual(holes(source, modules), [3, 4])
            modules["src/" + path] = "abbrev OtherVersion := Unit\n"
            self.assertEqual(holes(source, modules), [3, 4])

    def test_local_notation_wins_over_the_pinned_interpretation(self):
        source = f"import {MODULE}\n" + OPEN
        source += 'local prefix:max "⇓" => List\n'
        self.assertEqual(holes(source + PROOF), [4])
        custom = f"import {MODULE}\n" + OPEN + 'local prefix:max "¬" => List\n'
        self.assertEqual(holes(custom + f"example : ¬{MATH} := sorry\n"), [4])

    def test_partial_library_uses_selected_dependency_even_if_its_path_sorts_last(self):
        module = DEFS.replace(".", "/") + ".lean"
        extra = {module: "def LocalOnly (n : Nat) : Prop := 2 < n\n"}
        source = f"import {MODULE}\nexample : LocalOnly 3 := sorry\n"
        self.assertEqual(holes(source), [2])
        self.assertEqual(holes(source, extra), [])
        self.assertEqual(holes(source, {"z.lean": extra[module]}), [2])

    def test_competing_system_stops_exclusion_only_in_its_scope(self):
        header = (
            f"import {MODULE}\nopen Cslib.Logic Cslib.Logic.Modal\nopen scoped InferenceSystem\n"
        )
        alternative = "instance : HasInferenceSystem (Judgement W t A) := ⟨fun _ => Nat⟩\n"
        code = header + PROOF + "section\nlocal " + alternative + PROOF + "end\n" + PROOF
        self.assertEqual(holes(code), [7])
        imported = "import Other\n" + OPEN + PROOF
        self.assertEqual(holes(imported, {"Other.lean": header + alternative}), [3])
        unrelated = alternative.replace("Judgement W t A", "Reading")
        self.assertEqual(holes(imported, {"Other.lean": header + unrelated}), [])
        self.assertEqual(holes(imported, {"Other.lean": header + "local " + alternative}), [])

    def test_numeric_derivation_uses_its_instance(self):
        source = f"import {DEFS}\nopen Cslib.Logic\nopen scoped InferenceSystem\n"
        statement = "example : ⇓27 := by sorry\n"
        self.assertEqual(holes(source + statement), [4])
        for result, expected in [("True", []), ("27 = 27", []), ("Nat", [5]), ("Unit", [5])]:
            with self.subTest(result=result):
                instance = f"instance : HasInferenceSystem Nat := ⟨fun _ => {result}⟩\n"
                self.assertEqual(holes(source + instance + statement), expected)

    def test_attributes_require_visible_provider_and_typed_relation(self):
        source = f"import {EXT}\nimport Cslib.Foundations.Relation.Attr\n"
        declarations = """namespace Schedule
@[lts track]
def step (n k m : Nat) : Prop := n + k = m
@[lts plus "ₚ"]
def alternate (n k m : Nat) : Prop := k + n = m
@[reduction_sys "η"]
def next (n m : Nat) : Prop := n + 1 = m
end Schedule
open Schedule
"""
        examples = """example : 1 [2]⭢ 3 := sorry
example : 1 [2]⭢ₚ 3 := sorry
example : 1 [[2]]↠ₚ 3 := sorry
example : 1 ⭢η 2 := sorry
example : track.Tr 1 2 3 := sorry
example : plus.Tr 1 2 3 := sorry
"""
        self.assertEqual(holes(source + declarations + examples), [])
        self.assertEqual(len(holes(declarations + examples)), 6)
        wrong = declarations.replace(": Prop :=", ": Type :=")
        self.assertEqual(len(holes(source + wrong + examples)), 6)
        missing = {EXT.replace(".", "/") + ".lean": "def dummy := 1\n"}
        self.assertEqual(len(holes(source + declarations + examples, missing)), 5)

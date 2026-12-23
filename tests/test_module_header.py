"""Header-only import names drive program links and proof classification."""

import shutil
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.scoring import gate
from tests.test_semantics import trusted
from tools.header_study import reference

METADATA = 'deprecated_module (since := "2026-06-01")'
PROOF = "def Permit : Prop := True"
DATA = "abbrev Permit : Type := Nat"
STUDY = f"""import Base

{METADATA}

def pass : Permit := sorry

/-- Number of entries. -/
def entries : Nat := 2
"""


def module(report: dict, name: str = "Study.lean") -> dict:
    return next(f for f in report["files"] if f["path"] == name)


def names(report: dict) -> list[str]:
    return [i["name"] for i in module(report)["imports"]]


def scan(code: str) -> dict:
    return assess({"Study.lean": code})


REMAINDER = """structure Meter where
  field : Nat
instance : Mod Meter := ⟨fun n m => ⟨n.field % m.field⟩⟩
def Lean.Data.Html : Nat := 3
def passthrough (all : Nat → Nat) := all Lean.Data.Html
def remainder (html : Meter) : Meter := html%{field := sorry}
"""

TOUCH = """import«Std»def broken : Nat := sorry
def visit : Nat := 7
"""


class HeaderTests(unittest.TestCase):
    def test_unrelated_data_export_cannot_turn_a_proof_into_an_error(self):
        files = {"Study.lean": STUDY, "Base.lean": PROOF, "since.lean": DATA}
        before = assess(files)
        self.assertEqual(names(before), ["Base"])
        self.assertEqual(module(before)["local_imports"], ["Base.lean"])
        self.assertEqual(module(before)["proofs_excluded"], 1)
        self.assertTrue(gate(before, fail_on="error")["passed"])
        files["Study.lean"] = STUDY.replace("sorry", "by\n  exact sorry")
        after = assess(files, baseline=before)
        self.assertEqual(after["score"], before["score"])
        self.assertEqual(after["comparison"]["new"], 0)
        self.assertEqual(after["comparison"]["resolved"], 0)

    def test_unrelated_predicate_cannot_hide_code_in_a_partial_scan(self):
        report = assess({"Study.lean": STUDY, "since.lean": PROOF})
        self.assertEqual(module(report)["local_imports"], [])
        self.assertEqual(module(report)["proofs_excluded"], 0)
        errors = [d["declaration"] for d in report["findings"] if d["rule"] == "COR001"]
        self.assertEqual(errors, ["pass"])
        self.assertFalse(gate(report, fail_on="error")["passed"])

    def test_no_false_cycle_or_duplicate_import_from_metadata(self):
        other = "import Study\ndef lookup := entries + 3"
        r = assess({"Study.lean": STUDY, "Base.lean": PROOF, "since.lean": other})
        self.assertEqual(r["modules"]["cycle_groups"], [])
        self.assertEqual(r["modules"]["local_edges"], 2)
        r = scan("import since\n" + STUDY)
        self.assertNotIn("CON004", [d["rule"] for d in r["findings"]])
        self.assertEqual(names(r), ["since", "Base"])

    def test_only_one_identifier_per_import_even_before_new_commands(self):
        for tail in (METADATA, 'grind_annotated "2025-01-24"', "custom_verb file (flag := x)"):
            with self.subTest(tail=tail):
                self.assertEqual(names(scan(f"import Init\n{tail}\ndef x := 2")), ["Init"])

    def test_comments_and_layout_do_not_change_imports_or_modifiers(self):
        r = scan(
            """module
prelude
public /- explain -/ meta import
  Delta import all Delta meta
import Delta public import Delta import Delta
def x := 1"""
        )
        self.assertEqual(names(r), ["Delta"] * 5)
        self.assertEqual(module(r)["imports"][0], {"name": "Delta", "line": 4, "column": 3})
        self.assertNotIn("CON004", [d["rule"] for d in r["findings"]])
        r = scan("module import all Delta import all «Delta» def x := 1")
        self.assertEqual([d["rule"] for d in r["findings"]].count("CON004"), 1)

    def test_modules_can_share_names_with_commands_and_prefixes(self):
        for name in (
            "lemma",
            "nonmeta",
            "register_option",
            "all.Sail",
            "module.Base",
            "«all»",
            "«def»",
            "«A.B».K",
            "_C",
            "Ω₁",
        ):
            with self.subTest(name=name):
                r = scan(f"import\n{name}\ndef fee : Nat := sorry")
                self.assertEqual(names(r), [name])
                self.assertEqual(module(r)["units"], 1)
                self.assertFalse(gate(r, fail_on="error")["passed"])

    def test_quoted_neighbors_begin_fresh_tokens(self):
        r = scan("import«A»import«B»import«C»def fee : Nat := sorry")
        self.assertEqual(names(r), ["«A»", "«B»", "«C»"])
        self.assertEqual([i["column"] for i in module(r)["imports"]], [7, 16, 25])
        self.assertEqual(module(r)["declarations"][0]["name"], "fee")
        self.assertFalse(gate(r, fail_on="error")["passed"])
        r = scan("module import all«A» import«all» def x := 1")
        self.assertEqual(names(r), ["«A»", "«all»"])

    def test_body_starts_afresh_even_on_header_line(self):
        r = scan("import A namespace Moor\ndef visit : Nat := 7\nend Moor")
        self.assertEqual(names(r), ["A"])
        self.assertEqual(module(r)["declarations"][0]["name"], "Moor.visit")
        r = scan('import A notation "voyage" => 7\ndef visit : Nat := voyage')
        self.assertEqual(names(r), ["A"])
        self.assertEqual(module(r)["units"], 2)

    def test_incomplete_header_and_later_commands_do_not_donate_module_names(self):
        for start in (
            "import",
            "import all",
            "module\npublic import",
            "import #check",
            "import «unfinished",
        ):
            with self.subTest(start=start):
                self.assertEqual(names(scan(start)), [])
        for start in ("import", "module\nmeta import all", "import\nimport"):
            with self.subTest(start=start):
                r = scan(start + "\ndef fee : Nat := sorry")
                self.assertEqual(names(r), [])
                self.assertFalse(gate(r, fail_on="error")["passed"])
        self.assertEqual(names(scan("import A\ndef f := 0\nimport B\ndef g := 1")), ["A"])

    def test_only_actual_imports_can_supply_markup_syntax(self):
        # A prior use of the variable named all is unrelated to the HTML language.
        r = scan(REMAINDER)
        self.assertEqual(
            [d["declaration"] for d in r["findings"] if d["rule"] == "COR001"], ["remainder"]
        )

    def test_retain_the_first_body_declaration_after_quoted_import(self):
        before = scan(TOUCH)
        spaced = scan(TOUCH.replace("import«Std»def", "import «Std»\ndef"))
        self.assertEqual(names(before), ["«Std»"])
        self.assertEqual(before["score"], spaced["score"])
        self.assertEqual(before["summary"]["units"], 2)
        self.assertFalse(gate(before, fail_on="error")["passed"])
        self.assertEqual(before["findings"][0]["declaration"], "broken")

    def test_retain_export_and_documentation_after_header(self):
        files = {
            "Study.lean": "module import «Std» /-- Positive. -/public def Active : Prop := True",
            "Visit.lean": "import Study\ndef checked : Active := sorry",
        }
        r = assess(files)
        self.assertEqual(module(r, "Visit.lean")["proofs_excluded"], 1)
        self.assertNotIn("CLR001", [d["rule"] for d in r["findings"]])
        private = scan("module import Std private def fee : Nat := 3")
        self.assertEqual(module(private)["cohesion"]["public"], 0)

    def test_letterlike_symbols_are_complete_identifiers(self):
        for name in ("Ship.℃", "Zone℃", "A℧B", "℉", "⅏", "℀"):
            with self.subTest(name=name):
                self.assertEqual(names(scan(f"import {name} import B")), [name, "B"])


@unittest.skipUnless(shutil.which("lean"), "The optional reference requires Lean")
class CompiledHeaders(unittest.TestCase):
    def test_two_parser_reference_agrees_on_import_words_and_positions(self):
        cases = [
            "module prelude public meta import A import all Ω₁ import ℉",
            "import Ship.℃ import Zone℃ import A℧B",
            "import register_option import lemma import nonmeta",
            'import A\ndeprecated_module (since := "2026-06-01")',
            "module import all«A» import«all»",
            "import«A»import«B»import«C»def n : Nat := 0",
            "import «Harbor».«M.5» import «B»",
            "import /- prev /- nested -/ word -/ A import\n  B",
            "import A namespace Town\ndef area : Nat := 3\nend Town",
            "import A /-- A label. -/private def price : Nat := 0",
            "import A\n public section\n def value : Nat := 1\nend",
            "import def.Foo import all.Sail import «import»",
            "def item := 3",
        ]
        with tempfile.TemporaryDirectory() as wd:
            folder = Path(wd)
            files = {f"Fixture{i}.lean": s for i, s in enumerate(cases)}
            for name, text in files.items():
                (folder / name).write_text(text, encoding="utf-8")
            expected, fast_differences = reference(folder, list(files))
            # Lean's fast scanner can read the all in all.Sail as a modifier.
            self.assertLessEqual(set(fast_differences), {"Fixture11.lean"})
            for name, text in files.items():
                with self.subTest(code=text):
                    self.assertEqual(module(scan(text))["imports"], expected[name])

    def test_accepted_programs_retain_their_data_holes(self):
        for code, label in ((TOUCH, "broken"), (REMAINDER, "remainder")):
            with self.subTest(label=label):
                r = trusted(code)
                self.assertEqual(
                    [d["declaration"] for d in r["findings"] if d["severity"] == "error"], [label]
                )
                self.assertEqual(r["findings"][0]["rule"], "COR001")

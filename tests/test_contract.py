"""Validate actual output with JSON Schema and the published SARIF 2.1 schema."""

import hashlib
import json
import os
import shutil
import unittest
from importlib.util import find_spec
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.render import sarif

from .test_cli import cli
from .test_semantics import trusted


@unittest.skipUnless(
    find_spec("jsonschema"), "JSON schema validation needs the optional jsonschema package"
)
class ContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import jsonschema

        cls.schema = json.loads(cli("schema").stdout)
        jsonschema.Draft202012Validator.check_schema(cls.schema)
        cls.validator = jsonschema.Draft202012Validator(cls.schema)

    def test_schema_contract_and_excluded_ranges(self):
        code = "def f : Fin 3 := ⟨0, by\n  sorry⟩\ntheorem h : True := sorry"
        report = assess({"Edges.lean": code, "Proofs.lean": "theorem x : True := by trivial"})
        self.validator.validate(report)
        a, b, c, d = report["files"][0]["embedded_ranges"][0]
        self.assertEqual(code.splitlines()[a - 1][b - 1 :], "by")
        self.assertEqual(code.splitlines()[c - 1][: d - 1], "  sorry")
        current = assess({"Edges.lean": "def f : Nat := sorry"}, baseline=report)
        self.validator.validate(current)
        current["findings"][0]["line"] = 0
        self.assertFalse(self.validator.is_valid(current))

    def test_cross_path_links_and_legacy_baselines(self):
        earlier = assess({"Old.lean": "def route : Nat := sorry"})
        current = assess({"New.lean": "def route : Nat := sorry"}, baseline=earlier)
        self.validator.validate(current)
        current["comparison"]["possible_moves"][0]["previous"]["move_key"] = "mismatch"
        self.assertFalse(self.validator.is_valid(current))
        for item in earlier["findings"]:
            item.pop("move_key", None)
        self.validator.validate(earlier)
        current = assess({"New.lean": "def route : Nat := sorry"}, baseline=earlier)
        self.validator.validate(current)
        self.assertNotIn("possible_moves", current["comparison"])

    def test_no_code_and_modules(self):
        for result in [
            assess({"P.lean": "theorem h : True := by sorry"}),
            assess({"Example.lean": "#guard 4 == 4"}),
            assess({"A.lean": "import B\ndef f := 1", "B.lean": "import A\ndef g := 4"}),
        ]:
            self.validator.validate(result)

    @unittest.skipUnless(shutil.which("lean"), "Lean is optional")
    def test_actual_compiler_report(self):
        self.validator.validate(
            trusted(
                "def x : Nat := true\ntheorem h : True := sorry\n#guard false\n#guard let rec f (n : Nat) := n + 1; f 3 == 0"
            )
        )

    @unittest.skipUnless(
        os.environ.get("SARIF_SCHEMA"), "set SARIF_SCHEMA to the pinned local schema"
    )
    def test_published_sarif_schema(self):
        import jsonschema

        raw = Path(os.environ["SARIF_SCHEMA"]).read_bytes()
        self.assertEqual(
            hashlib.sha256(raw).hexdigest(),
            "c96eb2d311c37b0a38cbd18c52d79a68f778bbd2d831abed7412d9850740f785",
        )
        schema = json.loads(raw)
        before = assess({"Π.lean": "def π : Nat := sorry"})
        after = assess({"Π.lean": "def π : Nat := sorry\ndef y:=1"}, baseline=before)
        moved = assess({"New.lean": "def π : Nat := sorry"}, baseline=before)
        for result in [before, after, moved, assess({"P.lean": "theorem h : True := sorry"})]:
            jsonschema.validate(sarif(result), schema)

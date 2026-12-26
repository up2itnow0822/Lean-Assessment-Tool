"""Compare full scalar coverage with the compiler, including the excluded ranges."""

import shutil
import subprocess
import unittest
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.identifiers import identifier_continue, identifier_start
from lean_assess.lexer import lex
from lean_assess.model import Source
from lean_assess.prop_types import PropNames


class IdentifierLetters(unittest.TestCase):
    def test_boundaries(self):
        tokens = lex(Source("Letters.lean", "λx₁ => «Δᶜ».n x₁ᶜ Σ' β"))
        self.assertEqual(
            [t.value for t in tokens.tokens], ["λ", "x₁", "=>", "«Δᶜ».n", "x₁", "ᶜ", "Σ'", "β"]
        )

    def test_existing_move_keys_retain_modifier_notation(self):
        src = "def amount (α : Type) (x : αᵐᵒᵖ) : Nat := sorry\n"
        report = assess({"Exam.lean": src})
        finding = next(f for f in report["findings"] if f["rule"] == "COR001")
        self.assertIn("αᵐᵒᵖ", finding["excerpt"])
        self.assertEqual(finding["fingerprint"], "b5af3f49483dbfea591cfd89cc3317f7")
        self.assertEqual(finding["move_key"], "b5ec9afd0d446f0043a6cd8e121f510d")
        different = assess({"Exam.lean": src.replace("ᵐᵒ", "ᵐ ᵒ")})
        changed = next(f for f in different["findings"] if f["rule"] == "COR001")
        self.assertNotEqual(changed["move_key"], finding["move_key"])

    def test_export_is_local_to_the_import(self):
        scope = PropNames()
        self.assertTrue(scope.auto_type("star"))
        scope.import_module("Mathlib/Algebra/Star/Basic", False, False)
        self.assertFalse(scope.auto_type("star"))
        self.assertTrue(scope.auto_type("stars"))
        scope.exporting = True
        self.assertTrue(scope.auto_type("star"))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_all_identifier_characters(self):
        result = subprocess.run(
            ["lean", "--run", "tools/IdentifierOracle.lean"],
            cwd=Path(__file__).parents[1],
            text=True,
            capture_output=True,
            timeout=120,
            check=True,
        )
        oracle = {
            int(code): (first == "true", rest == "true")
            for code, first, rest in map(str.split, result.stdout.splitlines())
        }
        actual = {}
        for point in range(0x110000):
            c = chr(point)
            # The source reader handles a quoted name as one token.
            first = c != "«" and identifier_start(c)
            rest = identifier_continue(c)
            if first or rest:
                actual[point] = first, rest
        self.assertEqual(actual, oracle)

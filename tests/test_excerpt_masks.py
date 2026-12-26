"""Mask adjacent literal tokens without changing baseline identities."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from tests.test_assertions import evaluate

INVOICE = """def yen (n : Nat) : Nat := n
def flag (b : Bool) : Bool := b
local prefix:max "円" => yen
local prefix:max "判" => flag
def billed : Nat := 円8492607
def spaced : Nat := 円 8492607
def plain : Nat := yen 8492607
def shipped : Bool := 判true
def settled : Bool := 判Bool.false
def assured : Bool := 判_root_.Bool.true
def number : Nat := 円0x819AFE
def final : Nat := 円1_879_973
def copyOfAmount : Nat := 円円8492607
"""


class ExcerptMasks(unittest.TestCase):
    def verify(self, report):
        findings = {x["line"]: x for x in report["findings"] if x["rule"] == "CLR001"}
        for line in range(5, 14):
            self.assertIn("…", findings[line]["excerpt"])
            for word in ("true", "false", "8492607", "819AFE", "879_973"):
                self.assertNotIn(word, findings[line]["excerpt"])
        self.assertEqual(findings[5]["excerpt"], "def billed : Nat := 円 …")
        self.assertEqual(findings[13]["excerpt"], "def copyOfAmount : Nat := 円円 …")
        for fmt in ("html", "json", "markdown", "sarif", "text"):
            body = render(report, fmt)
            for marker in ("8492607", "819AFE", "879_973", "判true", "判Bool.false", "判_root_"):
                self.assertNotIn(marker, body)
        return findings[5]

    def test_source(self):
        item = self.verify(assess({"Receipt.lean": INVOICE}))
        self.assertEqual(item["fingerprint"], "e379c7cee766bd58e04549bdf4fa443d")
        self.assertEqual(item["move_key"], "a4ccb486c074a25594fbef8d06a71c55")
        changed = self.verify(assess({"Receipt.lean": INVOICE.replace("8492607", "8492608")}))
        self.assertNotEqual(changed["move_key"], item["move_key"])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.verify(evaluate(INVOICE))

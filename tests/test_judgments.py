"""Blindly labelled declarations and conservative limits for user-defined notation."""

import json
import shutil
import unittest
from pathlib import Path

from lean_assess.engine import assess

from .test_cli import cli
from .test_coursework import holes, positions

INPUTS = Path(__file__).parent / "fixtures" / "local-notation"
# The two modules were written and labelled independently of the scanner.
# Lean accepted each expected sort and rejected its opposite on all 24 lines.
DATA = {
    "Packets.lean": [
        (22, 42),
        (31, 51),
        (32, 51),
        (42, 53),
        (54, 50),
        (64, 51),
        (66, 47),
        (75, 63),
        (76, 27),
    ],
    "Quota.lean": [(20, 53), (21, 51), (33, 55)],
}


def change_proofs(name, text):
    retained = {line for line, _ in DATA[name]}
    out = []
    for line, row in enumerate(text.splitlines(keepends=True), 1):
        if line not in retained and "sorry" in row:
            head, _ = row.rsplit(" := ", 1)
            row = head + " := by\n  let hiddenDraft := [42].head!\n  exact sorry\n"
        out.append(row)
    return "".join(out)


class NotationTests(unittest.TestCase):
    def test_independent_data_and_proof_edits(self):
        for name, expected in DATA.items():
            with self.subTest(module=name):
                text = (INPUTS / name).read_text(encoding="utf-8")
                before = assess({name: text})
                self.assertEqual(holes(before), expected)
                self.assertEqual(before["summary"]["proofs_excluded"], len(expected))
                edited = change_proofs(name, text)
                self.assertEqual(edited.count("hiddenDraft"), len(expected))
                after = assess({name: edited})
                self.assertEqual(before["score"], after["score"])
                self.assertEqual(before["summary"], after["summary"])
                self.assertEqual(
                    [r["fingerprint"] for r in before["findings"]],
                    [r["fingerprint"] for r in after["findings"]],
                )
                self.assertNotIn("hiddenDraft", json.dumps(after))

    @unittest.skipUnless(shutil.which("lean"), "Compiler comparison requires Lean")
    def test_compiler_confirms_independent_holes(self):
        for name, expected in DATA.items():
            with self.subTest(module=name):
                run = cli(str(INPUTS / name), "--trusted-lean", "-f", "json")
                self.assertEqual(run.returncode, 0, run.stderr)
                result = json.loads(run.stdout)
                self.assertEqual(result["mode"], "trusted")
                self.assertEqual(holes(result), expected)
                self.assertEqual(result["summary"]["proofs_excluded"], len(expected))
                self.assertFalse([d for d in result["findings"] if d["rule"] == "COR006"])

    def test_bounds_and_unsupported_syntax_keep_data(self):
        cases = [
            ('infix:50 " ⋈ " => Both', "3 ⋈"),
            ('infix:50 " ⋈ " => Both', "⋈ 3"),
            ('infix:50 " ⋈ " => Both', "3 ⋈ ⋈ 3"),
            ('infixr:50 " ⋈ " => Both', " ⋈ ".join(["3"] * 1050)),
            ('infix:50 " ꝏ " => Both\n' * 9, "3 ꝏ 3"),
            ("infix:" + "7" * 5000 + ' " ⋈ " => Both', "3 ⋈ 3"),
            ('infix:unknown " ⋈ " => Both', "3 ⋈ 3"),
            ('infix:50 " ⋈ " => Both 3', "3 ⋈ 3"),
            ('notation a " ⋈ " b => Both a a', "3 ⋈ 3"),
            ('infix:50 " ⋈! " => Both', "3 ⋈ ! 3"),
            ('notation a " ⋈ " b => Both a b\ninfix:50 " ⋈ " => Fin', "3 ⋈ 3"),
        ]
        for i, (declaration, typ) in enumerate(cases):
            with self.subTest(case=i):
                source = (
                    "def Both (x y : Nat) : Prop := x = y\n"
                    f"{declaration}\nexample : {typ} := sorry\n"
                    "def remaining : Nat := sorry\n"
                )
                self.assertEqual(holes(assess({"Unknown.lean": source})), positions(source))

    def test_scoped_operator_expiry_and_competing_roles(self):
        source = """namespace Shipping
def Holds (m n : Nat) : Prop := m ≤ n
scoped infix:45 " packedBefore " => Holds
end Shipping
section
open scoped Shipping
example : 1 packedBefore 2 := by sorry
end
namespace Index
abbrev Row (m n : Nat) : Type := Fin (m+n+1)
scoped infix:45 " packedBefore " => Row
end Index
section
open scoped Index
example : 1 packedBefore 2 := sorry
open scoped Shipping
example : 1 packedBefore 2 := sorry
end
"""
        report = assess({"Scopes.lean": source})
        self.assertEqual(holes(report), positions(source)[1:])
        self.assertEqual(report["summary"]["proofs_excluded"], 1)

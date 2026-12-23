"""Ordinary, public and all imports expose different names at a signature."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.scoring import gate

BASE = """module
public def Live : Prop := True
public abbrev Amount := Nat
namespace Bank
abbrev Live := Nat
def Amount : Prop := True
end Bank
def ExtraProof : Prop := True
private def PrivateProof : Prop := True
"""
ROWS = """namespace Bank
def value : Live := sorry
#check (show Nat from value)
end Bank
def witness : ExtraProof := sorry
def privateWitness : PrivateProof := sorry
"""
PUBLIC = """namespace Bank
public def check : Live := sorry
def amount : Live := sorry
#check (show Nat from amount)
#check (show _root_.Live from check)
end Bank
"""
SECTIONS = """namespace Bank
public section
def check : Live := sorry
private def amount : Live := sorry
example : Live := sorry
end
def after : Live := sorry
end Bank
"""
BODIES = """namespace Bank
public def use : Nat := let amount : Live := sorry; amount
public abbrev posted : Nat := let evidence : Live := sorry; 5
@[expose] public def postedTwo : Nat := let evidence : Live := sorry; 6
end Bank
"""
PUBLIC_ALL = "module public import Account import all Account\n"
DEFAULTS = """namespace Bank
public def rate (amount : Amount := sorry) : Nat := amount + 1
public def signer (_proof : Live := sorry) : Nat := 10
public def balance (fee : Amount := let paid : Amount := sorry; paid) : Nat :=
  let amount : Live := sorry
  amount + fee
#check (show Nat → Nat from @rate)
#check (show _root_.Live → Nat from @signer)
end Bank
"""
MISSING_DATA = "module import all Account\nnamespace Bank\ndef value : Live := sorry\nend Bank"
MISSING_PROOF = (
    "module import all Account\ndef check : ExtraProof := sorry\ndef quantity : Nat := 1"
)
PLAIN = "module import Account\nnamespace Bank\ndef check : Live := sorry\nend Bank"


def errors(report):
    return [(d["rule"], d["declaration"]) for d in report["findings"] if d["severity"] == "error"]


def use(text, baseline=None):
    return assess({"Use.lean": text, "Account.lean": BASE}, baseline=baseline)


class VisibilityTests(unittest.TestCase):
    def test_import_all_exposes_more_names_in_either_order(self):
        for directive in (
            "import all Account",
            "meta import all Account",
            "import Account import all Account",
            "import all Account import Account",
            "public import Account import all Account",
            "import all Account public import Account",
        ):
            with self.subTest(imports=directive):
                r = use(f"module {directive}\n" + ROWS)
                self.assertEqual(errors(r), [("COR001", "Bank.value")])
                self.assertEqual(r["summary"]["proofs_excluded"], 2)
                self.assertEqual(r["modules"]["local_edges"], 1)
                self.assertNotIn("CON004", [d["rule"] for d in r["findings"]])

    def test_regular_import_does_not_expose_private_names(self):
        for tag in ("import", "meta import", "public import"):
            with self.subTest(ordinary=tag):
                r = use(PLAIN.replace("import", tag))
                self.assertFalse(errors(r))
                self.assertEqual(r["summary"]["proofs_excluded"], 1)

    def test_exported_and_private_headers_can_resolve_differently(self):
        for prefix in (PUBLIC_ALL, "module import all Account public import Account\n"):
            with self.subTest(header=prefix):
                r = use(prefix + PUBLIC)
                self.assertEqual(errors(r), [("COR001", "Bank.amount")])
                self.assertEqual(r["summary"]["proofs_excluded"], 1)
        local = assess({"One.lean": BASE + PUBLIC})
        self.assertEqual(errors(local), [("COR001", "Bank.amount")])
        self.assertEqual(local["summary"]["proofs_excluded"], 1)

    def test_public_section_returns_to_private_visibility(self):
        r = use(PUBLIC_ALL + SECTIONS)
        self.assertEqual(
            errors(r),
            [("COR001", "Bank.amount"), ("COR001", "<example>"), ("COR001", "Bank.after")],
        )
        self.assertEqual(r["summary"]["proofs_excluded"], 1)

    def test_default_body_can_see_private_types(self):
        r = use(PUBLIC_ALL + BODIES)
        self.assertEqual(errors(r), [("COR001", "Bank.use")])

    def test_binder_defaults_resolve_with_the_signature_and_not_the_body(self):
        r = use(PUBLIC_ALL + DEFAULTS)
        self.assertEqual(
            errors(r),
            [("COR001", "Bank.rate"), ("COR001", "Bank.balance"), ("COR001", "Bank.balance")],
        )
        self.assertEqual([f["line"] for f in r["findings"] if f["rule"] == "COR001"], [3, 5, 6])
        revised = use(PUBLIC_ALL + DEFAULTS.replace(": Live := sorry)", ": Live := by sorry)"), r)
        self.assertEqual(revised["score"], r["score"])
        self.assertEqual(revised["comparison"]["new"], 0)
        self.assertEqual(revised["comparison"]["resolved"], 0)

    def test_proof_only_revisions_and_program_gates(self):
        r = use(MISSING_PROOF)
        self.assertTrue(gate(r, fail_on="error")["passed"])
        revised = use(MISSING_PROOF.replace("sorry", "by\n  exact sorry"), r)
        self.assertEqual(r["score"], revised["score"])
        self.assertEqual(revised["comparison"]["new"], 0)
        clean = use(MISSING_DATA.replace("sorry", "7"))
        bad = use(MISSING_DATA, clean)
        self.assertFalse(gate(bad, fail_on="error")["passed"])
        self.assertEqual(bad["comparison"]["new"], 1)
        self.assertEqual(errors(bad), [("COR001", "Bank.value")])

    def test_uncommon_lean_letters_keep_their_imports(self):
        for suffix in ("᾽", "᾿", "῞", "῾", "϶", "Ϻ"):
            name = "Δοκιμη" + suffix
            with self.subTest(name=name):
                r = assess(
                    {
                        name + ".lean": "def Marked : Prop := True",
                        "Rules.lean": "def Approved : Prop := True",
                        "Use.lean": f"import {name} import Rules\ndef check : Marked := sorry\ndef ready : Approved := sorry\ndef fee : Nat := sorry",
                    }
                )
                self.assertEqual(errors(r), [("COR001", "fee")])
                self.assertEqual(r["modules"]["local_edges"], 2)
                self.assertEqual(r["summary"]["proofs_excluded"], 2)


@unittest.skipUnless(shutil.which("lean"), "The reference uses real, prebuilt Lean modules")
class CompiledVisibility(unittest.TestCase):
    def test_compiler_and_source_agree_on_the_same_holes(self):
        with tempfile.TemporaryDirectory() as wd:
            directory = Path(wd)
            (directory / "Account.lean").write_text(BASE, encoding="utf-8")
            env = {
                **os.environ,
                "LEAN_PATH": wd,
                "PYTHONPATH": str(Path(__file__).resolve().parents[1]),
            }
            subprocess.run(
                ["lean", "-o", "Account.olean", "Account.lean"],
                cwd=wd,
                env=env,
                check=True,
                timeout=60,
            )
            for source in (
                PUBLIC_ALL + PUBLIC,
                PUBLIC_ALL + SECTIONS,
                "module import all Account\n" + ROWS,
                PUBLIC_ALL + BODIES,
                PUBLIC_ALL + DEFAULTS,
            ):
                with self.subTest(text=source):
                    (directory / "Use.lean").write_text(source, encoding="utf-8")
                    result = subprocess.run(
                        [
                            sys.executable,
                            "-m",
                            "lean_assess",
                            "--trusted-lean",
                            "Use.lean",
                            "-f",
                            "json",
                        ],
                        cwd=wd,
                        env=env,
                        check=True,
                        capture_output=True,
                        text=True,
                        timeout=90,
                    )
                    compiled = json.loads(result.stdout)
                    static = use(source)
                    self.assertTrue(
                        all(code == "COR001" for code, _ in errors(compiled)), errors(compiled)
                    )
                    self.assertEqual(errors(static), errors(compiled))
                    self.assertEqual(
                        static["summary"]["proofs_excluded"], compiled["summary"]["proofs_excluded"]
                    )

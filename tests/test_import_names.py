"""Declaration lookup in a direct import with both predicates and executable data types."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess
from lean_assess.policy import Policy

from .test_cli import cli

ROOTS = ("modules/registry", "apps/rider")
REGISTRY = "modules/registry/Tickets/Availability.lean"
RIDER = "apps/rider/Runner/Display.lean"
MODEL = """def Available (n : Nat) : Prop := n > 0
namespace Runner
abbrev Available (n : Nat) : Type := Fin n
end Runner
namespace Tickets
def «Allowed» (n : Nat) : Prop := n > 0
def Usable : Prop := True
protected def Approved : Prop := True
def «From.Center» : Prop := True
namespace From
abbrev Center := Nat
end From
end Tickets
def Category : Prop := True
abbrev Seen := Nat
"""
CLIENT = """import Tickets.Availability
namespace Runner
def readSlot : Available 2 := sorry
def proofOfSlot : _root_.Available 2 := sorry
end Runner
open Tickets (Allowed Approved) in
def valid : Allowed 1 := sorry
open Tickets (Approved) in
def approved : Approved := sorry
section
open Tickets renaming Allowed → Admitted, Usable -> Valid
def accepted : Admitted 1 := sorry
def status : Valid := sorry
end
def Admitted (n : Nat) := Fin n
def actual : Admitted 2 := sorry
def plainName : Tickets.Allowed 1 := sorry
def quotedName : «Tickets».«Allowed» 1 := sorry
def dottedName : Tickets.«From.Center» := sorry
def center : Tickets.From.Center := sorry
def fromArg (Category : Type) : «Category» := sorry
def quotedArg («Category» : Type) : Category := sorry
def plainArg (Category : Type) : Category := sorry
section
variable («Category» : Type)
def sectionArg : Category := sorry
end
def outerProof : «Category» := sorry
def localProof («P» : Prop) : P := sorry
section
variable (Seen : Prop)
def proofInSection : «Seen» := sorry
end
"""
FILES = {REGISTRY: MODEL, RIDER: CLIENT}
POLICY = Policy(source_roots=ROOTS)


def holes(r: dict):
    return [(d["declaration"], d["line"]) for d in r["findings"] if d["rule"] == "COR001"]


class ImportedNames(unittest.TestCase):
    def test_imported_data_shadows_a_predicate_and_selective_names_are_scoped(self):
        r = assess(FILES, POLICY)
        self.assertEqual(
            holes(r),
            [
                ("Runner.readSlot", 3),
                ("actual", 16),
                ("center", 20),
                ("fromArg", 21),
                ("quotedArg", 22),
                ("plainArg", 23),
                ("sectionArg", 26),
            ],
        )
        self.assertEqual(r["summary"]["proofs_excluded"], 11)
        self.assertEqual(r["modules"]["local_edges"], 1)
        self.assertEqual(r, assess(dict(reversed(FILES.items())), POLICY))
        clean = CLIENT.replace("Allowed 1 := sorry", "Allowed 1 := by exact Nat.zero_lt_one")
        before = assess({**FILES, RIDER: clean}, POLICY)
        self.assertEqual(before["score"], r["score"])
        self.assertEqual(before["findings"], r["findings"])

    def test_quoted_local_references_keep_the_exact_declaration_spelling(self):
        text = """def «current» : Nat := 2
def «meter.hour» : Nat := current
def supply : Nat := «meter.hour»
def times («current» : Nat) : Nat := current + 1
def total : Nat := «current»
def count : Nat := 2
def «count» : Nat := 3
def «sorry» : Nat := 1
def keep : Nat := «sorry»
def top (xs : List Nat) := xs.«head!»
def invoke := IO.Process.«run»
"""
        report = assess({"Local.lean": text})
        refs = {row["name"]: row["references"] for row in report["files"][0]["declarations"]}
        self.assertEqual(refs["«meter.hour»"], ["«current»"])
        self.assertEqual(refs["times"], [])
        self.assertEqual(refs["supply"], ["«meter.hour»"])
        self.assertEqual(refs["total"], ["«current»"])
        self.assertEqual(refs["keep"], ["«sorry»"])
        self.assertEqual(holes(report), [])
        issues = {(d["rule"], d["line"]) for d in report["findings"]}
        self.assertTrue({("COR008", 7), ("COR003", 10), ("SEC004", 11)} <= issues)

    def test_keyword_and_structure_field_spelling_do_not_create_references(self):
        text = """def «where» : Nat := 1
def moduleName : Nat := 2
structure Banner where
  «moduleName» : Nat
def value : Nat := «where»
def «match» : Nat := moduleName
def number (x : Nat) : Nat := match x with
  | 0 => 2
  | n + 1 => n

abbrev UnitName := String
abbrev FieldNo := Nat
def next : Nat := 4
structure Batch where
  header : UnitName
  UnitName : Nat
  FieldNo : FieldNo
  next : Nat
  tag : Fin (next + 1)
"""
        r = assess({"Labels.lean": text})
        refs = {d["name"]: d["references"] for d in r["files"][0]["declarations"]}
        self.assertEqual(refs["Banner"], [])
        self.assertEqual(refs["Batch"], ["FieldNo", "UnitName"])
        self.assertEqual(refs["value"], ["«where»"])
        self.assertEqual(refs["«match»"], ["moduleName"])
        self.assertEqual(refs["number"], [])

    def test_loop_uses_the_collection_and_shadows_local_names(self):
        text = """def values : List Nat := [1, 2, 3]
def item : Nat := 42
def total : Nat := 5
def size : Nat := Id.run do
  let mut total := 0
  for item in values do
    total := total + item
  return total
"""
        r = assess({"Loops.lean": text})
        refs = {d["name"]: d["references"] for d in r["files"][0]["declarations"]}
        self.assertEqual(refs["size"], ["values"])

    def test_separate_data_module_contains_no_prop_keyword(self):
        more = "modules/registry/Tickets/Collection.lean"
        files = {
            REGISTRY: "def Allowed (n : Nat) : Prop := n > 0",
            more: "namespace Runner\nabbrev Allowed (n : Nat) := Fin n\nend Runner",
            RIDER: """import Tickets.Availability
import Tickets.Collection
namespace Runner
def use : Allowed 2 := sorry
def realProof : _root_.Allowed 2 := sorry
end Runner
""",
        }
        self.assertEqual(holes(assess(files, POLICY)), [("Runner.use", 4)])
        files[RIDER] = files[RIDER].replace("import Tickets.Collection", "")
        self.assertFalse(holes(assess(files, POLICY)))

    def test_hidden_protected_and_scoped_names_do_not_leak(self):
        for opening, retained in [
            ("open Tickets", [4]),
            ("open Tickets (Approved)", [3, 5]),
            ("open Tickets hiding Allowed Usable", [3, 4, 5]),
            ("open Tickets (Allowed)", [4, 5]),
            ("open Tickets (Allowed Usable)", [4]),
            ("open scoped Tickets", [3, 4, 5]),
            ("open Tickets in", [4, 5]),
        ]:
            source = f"""import Tickets.Availability
{opening}
def first : Allowed 3 := sorry
def second : Approved := sorry
def third : Usable := sorry
"""
            with self.subTest(opening=opening):
                r = assess({REGISTRY: MODEL, RIDER: source}, POLICY)
                self.assertEqual([line for _, line in holes(r)], retained)

    def test_conflicting_exports_cannot_hide_data(self):
        declarations = {"A.lean": "def Price : Prop := True", "B.lean": "abbrev Price := Nat"}
        for a, b in (("A", "B"), ("B", "A")):
            code = f"import {a}\nimport {b}\ndef cost : Price := sorry"
            self.assertEqual(holes(assess({**declarations, "Use.lean": code})), [("cost", 3)])

    @unittest.skipUnless(shutil.which("lean"), "Lean required for the semantic comparison")
    def test_match_compiler_on_original_two_module_package(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for path, text in FILES.items():
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text, encoding="utf-8")
            build = subprocess.run(
                ["lean", "-R", ROOTS[0], "-o", str(Path(REGISTRY).with_suffix(".olean")), REGISTRY],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=45,
                check=False,
            )
            self.assertEqual(build.returncode, 0, build.stderr + build.stdout)
            args = [
                ".",
                "--project-root",
                ".",
                "--source-root",
                ROOTS[0],
                "--source-root",
                ROOTS[1],
                "-f",
                "json",
            ]
            env = {"LEAN_PATH": os.pathsep.join(str(root / d) for d in ROOTS)}
            check = subprocess.run(
                ["lean", "-R", ROOTS[1], RIDER],
                cwd=root,
                env={**os.environ, **env},
                capture_output=True,
                text=True,
                timeout=45,
                check=False,
            )
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            result = cli(*args, "--trusted-lean", cwd=root, env=env)
            self.assertEqual(result.returncode, 0, result.stderr)
            compiler, source = json.loads(result.stdout), assess(FILES, POLICY)
            self.assertEqual(holes(compiler), holes(source))
            for a, b in zip(compiler["files"], source["files"], strict=True):
                self.assertEqual(a["proof_ranges"], b["proof_ranges"])
                self.assertEqual(a["units"], b["units"])
            self.assertEqual(compiler["score"], source["score"])

"""Stable relative paths for scanning an unchanged subset of a project."""

import json
import tempfile
import unittest
from pathlib import Path
from urllib.parse import unquote

from .test_cli import cli


class ProjectRootTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.project = self.base / "Checkout"
        self.module = self.project / "Parcel"
        self.module.mkdir(parents=True)
        self.queue = self.module / "Queue.lean"
        self.queue.write_text("def nextRef (xs : List Nat) : Nat := xs.head!\n", encoding="utf-8")
        self.other = self.project / "Other.lean"
        self.other.write_text("def missing : Nat := sorry\n", encoding="utf-8")

    def test_no_rename_when_scanning_a_subset(self):
        previous = self.base / "full.json"
        p = cli(".", "-f", "json", "-o", str(previous), cwd=self.project)
        self.assertEqual(p.returncode, 0, p.stderr)
        for target in (
            "Parcel",
            "Parcel/Queue.lean",
            "Parcel/../Parcel/Queue.lean",
            str(self.queue),
        ):
            with self.subTest(target=target):
                r = cli(
                    target,
                    "--project-root",
                    ".",
                    "--baseline",
                    str(previous),
                    "--fail-on",
                    "warning",
                    "-f",
                    "json",
                    cwd=self.project,
                )
                self.assertEqual(r.returncode, 0, r.stderr)
                data = json.loads(r.stdout)
                self.assertNotIn(str(self.project), r.stdout)
                self.assertEqual([f["path"] for f in data["files"]], ["Parcel/Queue.lean"])
                c = data["comparison"]
                self.assertEqual(c["new"], 0)
                self.assertEqual(c["resolved"], 0)
                self.assertEqual(c["retained"], 2)
                self.assertEqual(c["out_of_scope"], 2)
                self.assertEqual(c["missing_files"], ["Other.lean"])
                self.assertIsNone(c["score_delta"])
                self.assertTrue(all(d["state"] == "retained" for d in data["findings"]))

    def test_unrelated_same_named_file_is_not_retained(self):
        copy = self.project / "Extras"
        copy.mkdir()
        (copy / self.queue.name).write_bytes(self.queue.read_bytes())
        first = cli(
            "Parcel/Queue.lean",
            "--project-root",
            ".",
            "-f",
            "json",
            "-o",
            "prior.json",
            cwd=self.project,
        )
        self.assertEqual(first.returncode, 0, first.stderr)
        r = cli(
            "Extras/Queue.lean",
            "--project-root",
            ".",
            "--baseline",
            "prior.json",
            "-f",
            "json",
            "--fail-on",
            "warning",
            cwd=self.project,
        )
        self.assertEqual(r.returncode, 1, r.stderr)
        c = json.loads(r.stdout)["comparison"]
        self.assertEqual((c["new"], c["retained"], c["out_of_scope"]), (2, 0, 2))
        self.assertEqual(c["added_files"], ["Extras/Queue.lean"])

    def test_anchor_does_not_read_siblings_or_load_unselected_imports(self):
        (self.project / "Invalid.lean").write_bytes(b"\0")
        r = cli("Parcel", "--project-root", ".", "-f", "json", cwd=self.project)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout)["summary"]["files"], 1)

    def test_anchored_modules_keep_imported_predicates(self):
        (self.module / "Base.lean").write_text(
            "namespace Parcel\ndef Allowed (n : Nat) : Prop := n > 0\nend Parcel"
        )
        (self.module / "Use.lean").write_text(
            "import Parcel.Base\ndef checked : Parcel.Allowed 1 := sorry\ndef count : Nat := sorry"
        )
        r = cli("Parcel", "--project-root", ".", "-f", "json", cwd=self.project)
        self.assertEqual(r.returncode, 0, r.stderr)
        data = json.loads(r.stdout)
        self.assertEqual(data["summary"]["proofs_excluded"], 1)
        self.assertEqual(data["modules"]["local_edges"], 1)
        self.assertEqual([i["line"] for i in data["findings"] if i["rule"] == "COR001"], [3])

    def test_unicode_punctuation_and_relative_uri_from_nested_workdir(self):
        special = self.module / "β flags #2%?.lean"
        special.write_text("def current : Nat := sorry\n", encoding="utf-8")
        r = cli("--project-root", "..", special.name, "-f", "sarif", cwd=self.module)
        self.assertEqual(r.returncode, 0, r.stderr)
        rows = json.loads(r.stdout)["runs"][0]["results"]
        self.assertTrue(rows)
        for row in rows:
            uri = row["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            self.assertEqual(uri, "Parcel/%CE%B2%20flags%20%232%25%3F.lean")
            self.assertEqual(self.project / unquote(uri), special)

    def test_exclusions_deduplication_and_unchanged_default(self):
        policy = self.project / "quality.toml"
        policy.write_text('exclude = ["Parcel/Queue.lean"]\n')
        p = cli(
            ".",
            "Parcel/Queue.lean",
            "--project-root",
            ".",
            "--config",
            policy.name,
            "-f",
            "json",
            cwd=self.project,
        )
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual([f["path"] for f in json.loads(p.stdout)["files"]], ["Other.lean"])
        p = cli(
            "Parcel", "Parcel/Queue.lean", "--project-root", ".", "-f", "json", cwd=self.project
        )
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual([f["path"] for f in json.loads(p.stdout)["files"]], ["Parcel/Queue.lean"])
        old = cli("Parcel", "-f", "json", cwd=self.project)
        self.assertEqual(json.loads(old.stdout)["files"][0]["path"], "Queue.lean")

    def test_invalid_roots_stdin_and_escapes_fail_before_writing(self):
        sibling = self.base / "Checkout-copy"
        sibling.mkdir()
        (sibling / "Other.lean").write_text("def unrelated := 1")
        link = self.base / "linked"
        link.symlink_to(self.project, target_is_directory=True)
        cases = [
            ("Other.lean", str(self.other)),
            ("Other.lean", "missing"),
            ("Other.lean", str(link)),
            ("../Checkout-copy/Other.lean", "."),
            ("../Checkout-copy", "."),
            ("-", "."),
            ("../linked/Other.lean", ".."),
            ("Other.lean", "../linked/.."),
            ("../linked/../Checkout/Other.lean", "."),
            ("Other.lean", "missing/.."),
            ("missing/../Parcel/Queue.lean", "."),
            ("Other.lean/../Parcel/Queue.lean", "."),
            ("Parcel/Queue.lean/", "."),
            ("", "."),
            ("Other.lean", ""),
        ]
        for target, root in cases:
            with self.subTest(target=target, root=root):
                r = cli(
                    target,
                    "--project-root",
                    root,
                    "--bundle",
                    "never",
                    text="def x := 1",
                    cwd=self.project,
                )
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertNotIn("Traceback", r.stderr)
                self.assertNotIn("unrecognized arguments", r.stderr)
                self.assertFalse((self.project / "never").exists())

"""Nested source names stay relative, unambiguous and inert throughout local requests."""

import io
import itertools
import stat
import unicodedata
import unittest
import zipfile
from bisect import bisect_right

from lean_assess.engine import assess
from lean_assess.web import _review, source_archive
from lean_assess.working_copy import unassigned_boundaries

LABELS = {
    "Lib/West/Basic.lean": "\ufeffdef west : Nat := 1\r\n",
    "Lib/East/Basic.lean": "def east : Nat := 2\n",
    "Lib/Δ.lean": "import Lib.East.Basic\nimport Lib.West.Basic\ndef sum := east + west\n",
    "Proofs/Only.lean": "theorem unseen : True := by trivial\n",
    "Reserved for later.lean": "",
}


class ProjectSelection(unittest.TestCase):
    def test_deterministic_nested_archive(self):
        data = source_archive({"project": True, "files": LABELS})
        reverse = dict(reversed(LABELS.items()))
        self.assertEqual(data, source_archive({"project": True, "files": reverse}))
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            self.assertIsNone(z.testzip())
            self.assertEqual(z.namelist(), sorted(LABELS))
            for f in z.infolist():
                self.assertEqual(f.external_attr >> 16, stat.S_IFREG | 0o600)
                self.assertEqual(f.compress_type, zipfile.ZIP_STORED)
                self.assertEqual(z.read(f), LABELS[f.filename].encode())
        answer = _review({"files": reverse, "project": True})
        self.assertEqual(answer, assess(LABELS))
        self.assertEqual(answer["modules"]["local_edges"], 2)
        self.assertEqual(answer["summary"]["proofs_excluded"], 1)

    def test_each_folder_is_validated(self):
        reserved = [
            "",
            ".",
            "..",
            " .",
            "-root",
            ".private",
            ".. ",
            "a ",
            "a.",
            "C:",
            "A\\B",
            "NUL",
            "con",
            "prn.txt",
            "CONin$",
            "CONOUT$.txt",
            "aux .part",
            "COM5",
            "LPT²",
            "Lpt９.pdf",
            "part\u202e",
            "sub\u00adfolder",
            "／tmp",
            "x＼y",
            "．．",
            "｡.／",
            "a\u3000",
            "a\u2028b",
            "a\nb",
            "x\x00y",
            "µ" * 128,
            "node_modules",
            "__pycache__",
            ".lake",
            ".git",
            "NODE_MODULES",
        ]
        for token in reserved:
            with self.subTest(token=token):
                self.reject([f"Std/{token}/Example.lean"])

    def test_path_conflicts_in_either_order(self):
        for a, b in [
            ("A.lean", "A.lean/Next.lean"),
            ("Foo.lean", "foo.lean/Main.lean"),
            ("Right/A.lean", "right/B.lean"),
            ("N/Left/Lib.lean", "N/Left/LIB.lean"),
            ("N/Doc/Lib.lean", "N/Ｄoc/Module.lean"),
            ("Lib/é/A.lean", "Lib/e\u0301/B.lean"),
            ("Ω/Σ.lean", "Ω/ς.lean"),
            ("Lib/Straße.lean", "Lib/STRASSE.lean"),
            ("I/A.lean", "ı/B.lean"),
        ]:
            for pair in itertools.permutations((a, b)):
                with self.subTest(pair=pair):
                    self.reject(pair)

    def test_uppercase_and_decomposed_greek_paths(self):
        for word in ["Μαΐου", "ΐ", "ΰ", "ᾷ", "ῇ", "ῒ", "ΐ", "ῗ", "ῢ", "ΰ", "ῧ", "ῷ"]:
            upper = word.upper()
            self.assertNotEqual(word, upper)
            with self.subTest(word=word):
                self.reject([f"Books/{word}.lean", f"Books/{upper}.lean"])
                self.reject([f"{upper}/A.lean", f"{word}/B.lean"])
        self.reject(["ᾷ.lean", "ᾷ".title() + ".lean"])

    def test_labels_from_different_unicode_versions(self):
        # U+A7CB, the uppercase form of ɤ, was added in Unicode 16.
        # An older runtime must reject the unknown letter. A newer one detects the alias.
        self.reject(["ɤ.lean", "Ɤ.lean"])
        self.reject(["𐞑.lean", "ɤ.lean"])
        self.reject(["Lib/noncharacter\ufdd0.lean"])

    def test_server_character_table_transition_points(self):
        points = unassigned_boundaries()
        self.assertIs(points, unassigned_boundaries())
        self.assertEqual(points, tuple(sorted(set(points))))
        self.assertEqual(len(points) % 2, 0)
        for point in points:
            for code in (point - 1, point):
                if 0 <= code < 0x110000:
                    self.assertEqual(
                        bisect_right(points, code) % 2 == 1, unicodedata.category(chr(code)) == "Cn"
                    )

    def test_single_file_and_strict_opt_in(self):
        parts = {"files": {"A/B.lean": "def n := 1"}}
        self.assertEqual(_review(parts), _review(parts | {"project": True}))
        with self.assertRaises(ValueError):
            source_archive(parts)
        for parameter in [None, False, 0, 1, "true", "A", [], {}]:
            for action in [source_archive, _review]:
                with self.subTest(value=parameter), self.assertRaises(ValueError):
                    action(parts | {"project": parameter})
        for extra in [{"trusted": True}, {"path": "sample"}, {"config": {}}, {"run": False}]:
            with self.assertRaises(ValueError):
                _review(parts | {"project": True} | extra)

    def test_size_and_text_constraints(self):
        empty = {"files": {"A.lean": ""}}
        with self.assertRaises(ValueError):
            _review(empty)
        result = _review(empty | {"project": True})
        self.assertIsNone(result["score"]["overall"])
        root = "Lib/" + "m" * 231 + ".lean"
        self.assertEqual(len(root), 240)
        self.assertEqual(_review({"files": {root: " "}, "project": True})["files"][0]["path"], root)
        self.reject(["L" + root])
        self.reject([f"X/F{i}.lean" for i in range(101)])
        self.reject(["A/B.txt"])
        for invalid in [12, None, "\0", "x\ud800"]:
            with self.assertRaises(ValueError):
                source_archive({"project": True, "files": {"A/B.lean": invalid}})

    def reject(self, names):
        payload = {"project": True, "files": dict.fromkeys(names, "def a := 1")}
        for consumer in [source_archive, _review]:
            with self.assertRaises(ValueError):
                consumer(payload)

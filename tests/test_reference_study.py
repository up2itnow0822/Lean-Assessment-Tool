"""Exercise the independent Lean editor-index comparison on compact witnesses."""

from __future__ import annotations

import unittest

from lean_assess.engine import assess
from tools.reference_study import compare, coordinates, read_index


class ReferenceStudy(unittest.TestCase):
    def setUp(self):
        self.text = (
            "def target : Nat := 4\n"
            "def used : Nat := target + target\n"
            "def evidence : Nat := have h : target = 4 := rfl; 3\n"
            "theorem proof : target = 4 := rfl\n"
            "def unrelated : Nat := 3\n"
        )
        private = "_private.A.0.used"
        declarations = ["target", private, "evidence", "proof", "unrelated"]
        self.data = {
            "version": 6,
            "module": "A",
            "decls": {name: [i, 0, i, 50, i, 4, i, 10] for i, name in enumerate(declarations)},
            "references": [
                [0, "A", "target"],
                {
                    "definition": [0, 4, 0, 10],
                    "usages": [
                        [1, 18, 1, 24, private],
                        [1, 27, 1, 33, private],
                        [2, 31, 2, 37, "evidence"],
                        [3, 16, 3, 22, "proof"],
                        [4, 5, 4, 11],
                        [4, 5, 4, 11, "used"],
                    ],
                },
                [0, "B", "target"],
                {"definition": None, "usages": [[4, 5, 4, 11, "unrelated"]]},
            ],
        }
        self.file = assess({"A.lean": self.text})["files"][0]

    def test_only_same_file_positioned_programs_count_once(self):
        index = read_index(self.data)
        values = compare(self.text, self.file, index)
        self.assertEqual(values["eligible_sources"], 4)
        self.assertEqual(values["eligible_targets"], 4)
        self.assertEqual(values["excluded_proof_mentions"], 1)
        self.assertEqual((values["indexed"], values["reported"], values["matched"]), (1, 1, 1))

    def test_both_directions_are_visible(self):
        self.file["declarations"][1]["references"] = ["unrelated"]
        counts = compare(self.text, self.file, read_index(self.data))
        self.assertEqual((counts["indexed"], counts["reported"], counts["matched"]), (1, 1, 0))

    def test_utf16_positions_use_scalars_and_one_based_lines(self):
        text = ["-- UTF16", "α🔭, δ"]
        self.assertEqual(coordinates(text, 1, 5), (2, 5))

    def test_ambiguous_names_and_incompatible_index_are_rejected(self):
        self.data["decls"]["«target»"] = self.data["decls"]["target"]
        counts = compare(self.text, self.file, read_index(self.data))
        self.assertEqual(counts["eligible_targets"], 3)
        self.assertEqual(counts["indexed"], 0)
        self.data["references"].pop()
        with self.assertRaises(ValueError):
            read_index(self.data)
        self.data["version"] = 7
        with self.assertRaises(ValueError):
            read_index(self.data)

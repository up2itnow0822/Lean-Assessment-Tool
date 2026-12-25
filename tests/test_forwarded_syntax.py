"""A forwarded syntax form can be a proposition in one scope and data in another."""

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from lean_assess.engine import assess

from .test_cli import cli

CELLS = """structure Grid where
  inside : Nat → Nat → Prop
  Cell : Nat → Nat → Type

def board : Grid where
  inside i j := i + j < 8
  Cell i j := Fin (i + j + 1)

namespace Bounds
scoped infix:52 " ⋖ᵍ " => Grid.inside board
scoped notation:52 i:53 " ⋖[" grid "] " j:53 => Grid.inside grid i j
end Bounds

namespace Cells
scoped infix:52 " ⋖ᵍ " => Grid.Cell board
scoped notation:52 i:53 " ⋖[" grid "] " j:53 => Grid.Cell grid i j
end Cells
"""

CLIENT = """import Left
import Right
def carry := 1
section
open scoped Bounds
example : 2 ⋖ᵍ 1 := by sorry
example (i j : Nat) : i ⋖[board] j := sorry
def ready : Nat :=
  have _bound : 1 ⋖[board] 3 := by sorry
  carry
end
section
open scoped Cells
example : 2 ⋖ᵍ 1 := by sorry
example (i j : Nat) : i ⋖[board] j := sorry
def selected : Nat :=
  let _cell : 1 ⋖[board] 3 := by sorry
  carry
end
open Bounds in
example : 1 ⋖[board] 1 := sorry
open Cells in
example : 1 ⋖[board] 1 := sorry
#guard ready == 1
"""

FILES = {
    "Grid.lean": CELLS,
    "Left.lean": "import Grid\n",
    "Right.lean": "import Grid\n",
    "Use.lean": CLIENT,
}


def failures(report):
    return [
        (d["path"], d["line"], d["column"], d["rule"])
        for d in report["findings"]
        if d["severity"] == "error"
    ]


class ForwardedSyntax(unittest.TestCase):
    def check(self, report):
        expected = [
            ("Use.lean", i, text.index("sorry") + 1, "COR001")
            for i, text in enumerate(CLIENT.splitlines(), 1)
            if i in {14, 15, 17, 23}
        ]
        self.assertEqual(failures(report), expected)
        self.assertEqual(report["summary"]["checks"], 1)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        file = next(f for f in report["files"] if f["path"] == "Use.lean")
        ready = next(d for d in file["declarations"] if d["name"] == "ready")
        self.assertEqual(ready["references"], ["carry"])

    def test_forwarded_once_through_two_paths(self):
        self.check(assess(FILES))
        self.check(assess(dict(reversed(FILES.items()))))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_native_diamond(self):
        with tempfile.TemporaryDirectory() as wd:
            for name, text in FILES.items():
                Path(wd, name).write_text(text, encoding="utf-8")
                if name == "Use.lean":
                    continue
                subprocess.run(
                    ["lean", "-o", name.removesuffix(".lean") + ".olean", name],
                    env={**os.environ, "LEAN_PATH": wd},
                    cwd=wd,
                    timeout=45,
                    check=True,
                )
            run = cli(
                "--trusted-lean", "Use.lean", "-f", "json", env={"LEAN_PATH": wd}, cwd=Path(wd)
            )
            self.assertEqual(run.returncode, 0, run.stderr)
            self.check(json.loads(run.stdout))

    def test_private_import_stops_forwarding(self):
        files = {
            "A.lean": "module\npublic section\n" + CELLS,
            "Z.lean": "import B\nopen scoped Bounds\nexample : 2 ⋖ᵍ 1 := sorry\n",
        }
        for modifier, count in [("", 1), ("public ", 0)]:
            with self.subTest(modifier=modifier):
                report = assess({**files, "B.lean": f"module\n{modifier}import A\n"})
                self.assertEqual(len(failures(report)), count)

    def test_incompatible_results_do_not_exclude_the_application(self):
        use = """import Grid
open scoped Cells Bounds
example : 1 ⋖[board] 2 := sorry
example : 2 ⋖ᵍ 3 := sorry
"""
        report = assess({"Grid.lean": CELLS, "Use.lean": use})
        self.assertEqual([item[1] for item in failures(report)], [3, 4])

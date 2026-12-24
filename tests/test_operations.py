"""Distinguish inert library references from variables and unrelated definitions."""

import json
import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_recursive_blocks import source

NAMES = [
    "unsafeCast",
    "unsafeIO",
    "unsafeBaseIO",
    "unsafeEIO",
    "loadDynlib",
    "sorryAx",
    "panic",
    "dbgTrace",
    "dbgTraceIfShared",
    "head!",
    "get!",
]
QUALIFIED = [
    "IO.ofExceptUnsafe",
    "IO.Process.spawn",
    "IO.Process.run",
    "IO.Process.output",
    "IO.Process.exit",
    "IO.Process.Child.spawn",
    "IO.Process.exec",
    "IO.FS.removeFile",
    "IO.FS.removeDir",
    "IO.FS.removeDirAll",
    "Lean.loadPlugin",
    "Lean.loadDynlib",
]
OPERATIONS = {
    "IO.Process": ("spawn", "output", "run"),
    "IO.FS": ("removeFile", "removeDir", "removeDirAll"),
}


def controls() -> str:
    """Only evaluate original arithmetic. Each answer must reduce to the expected Nat."""
    lines = []
    for i, name in enumerate(NAMES):
        lines.append(f"namespace Count{i}")
        forms = (
            (f"({name} : Nat) : Nat := {name} + 1", " 4", 5),
            (f": Nat := let {name} := 5; {name} + 1", "", 6),
            (f": Nat := (fun {name} : Nat => {name} + 1) 6", "", 7),
            (f": Nat := {name} 7 where {name} (n : Nat) := n + 1", "", 8),
            (f": Nat := match some 8 with | some {name} => {name} + 1 | none => 0", "", 9),
        )
        for j, (body, arg, expected) in enumerate(forms):
            lines += [f"def value{j} {body}", f"#guard value{j}{arg} == {expected}"]
        lines.append(f"end Count{i}")
    for i, name in enumerate(NAMES + QUALIFIED):
        lines += [
            f"namespace Measure{i}",
            f"def {name} : Nat := 11",
            f"def total : Nat := {name} + 1",
            "#guard total == 12",
            f"end Measure{i}",
        ]
    return "\n".join(lines) + "\n"


def references():
    """Check definitional equality without applying an IO operation."""
    lines, expected = [], {}
    for parent, names in OPERATIONS.items():
        for leaf in names:
            target = parent + "." + leaf
            namespace = "Probe" + str(len(lines))
            using = f"open {parent}"
            for i, (before, expression) in enumerate(
                (
                    ("", target),
                    ("", "_root_." + target),
                    ("", parent + ".«" + leaf + "»"),
                    ("open IO", target[3:]),
                    (using, leaf),
                    (using + f" ({leaf})", leaf),
                    (using + " in", leaf),
                    (using + f" renaming {leaf} → action", "action"),
                    ("", leaf),
                    (f"export {parent} ({leaf})", leaf),
                    (using, f"let {leaf} := 17; {leaf}"),
                    (using, f"(fun {leaf} : Nat => {leaf}) 17"),
                    (f"def {target} := 17", target),
                    (using + f" hiding {leaf}\ndef {leaf} := 17", leaf),
                )
            ):
                ns = parent if i == 8 else namespace + "_" + str(i)
                name = f"value{len(lines)}"
                lines.append("namespace " + ns)
                lines.extend(before.splitlines())
                prefix = f"def {name} := "
                lines.append(prefix + expression)
                want = "17"
                if i < 10:
                    want = "_root_." + target
                    code = "SEC004" if parent == "IO.Process" else "SEC007"
                    expected[len(lines), len(prefix) + 1] = code, target
                lines += [f"example : {name} = {want} := rfl", "end " + ns]
    return "\n".join(lines) + "\n", expected


PARCEL = """import Std
structure Parcel where
  size : Nat
namespace Parcel
def get! (x : Parcel) : Nat := x.size
def head! (x : Parcel) : Nat := x.size
end Parcel
def unpack (p : Parcel) := p.get! + p.head!
#guard unpack ⟨4⟩ == 8
open List renaming head! → firstItem
def firstItemOf (xs : List Nat) : Nat := firstItem xs
#guard firstItemOf [5,7] == 5
def ordinary (xs : List Nat) := xs.head!
#guard ordinary [6] == 6
"""


def op_rows(report):
    ids = {"COR001", "COR002", "COR003", "SEC002", "SEC004", "SEC007", "SEC008", "CLR007"}
    return [f for f in report["findings"] if f["rule"] in ids]


def check_controls(case, read):
    report = read(controls())
    case.assertEqual(report["summary"]["checks"], 78)
    case.assertEqual(op_rows(report), [])
    case.assertTrue(gate(report, fail_on="error")["passed"])


def check_references(case, read, evidence):
    text, expected = references()
    report = read(text)
    case.assertEqual(report["summary"]["proofs_excluded"], 84)
    case.assertEqual(len(expected), 60)
    seen = op_rows(report)
    case.assertEqual(len(seen), len(expected))
    case.assertFalse(gate(report, fail_on="warning")["passed"])
    case.assertTrue(gate(report, fail_on="error")["passed"])
    observed = {(d["line"], d["column"]): d["rule"] for d in seen}
    case.assertEqual(observed, {key: v[0] for key, v in expected.items()})
    for row in seen:
        case.assertEqual(row["evidence"], evidence, row)
        case.assertIn(expected[row["line"], row["column"]][1], row["message"])
    exported = json.loads(render(report, "sarif"))["runs"][0]["results"]
    alerts = [r for r in exported if r["ruleId"] in {"SEC004", "SEC007"}]
    locations = [r["locations"][0]["physicalLocation"]["region"] for r in alerts]
    case.assertEqual([(p["startLine"], p["startColumn"]) for p in locations], sorted(expected))


def check_accessors(case, read, evidence):
    report = read(PARCEL)
    case.assertTrue(gate(report, fail_on="error")["passed"])
    rows = op_rows(report)
    case.assertEqual([(d["line"], d["column"]) for d in rows], [(11, 42), (13, 33)])
    for row in rows:
        case.assertEqual(row["rule"], "COR003")
        case.assertIn("List.head!", row["message"])
        case.assertEqual(row["evidence"], evidence)


class OperationTests(unittest.TestCase):
    def test_control_values(self):
        check_controls(self, source)

    def test_opened_references(self):
        check_references(self, source, "source")

    def test_accessors(self):
        check_accessors(self, source, "source")

    def test_forwarded_export(self):
        files = {
            "Library.lean": "namespace Job\nexport IO.Process (output)\nend Job\n",
            "Work.lean": "import Library\nopen Job\ndef action := output\n",
        }
        hits = op_rows(assess(files))
        self.assertEqual(
            [(x["path"], x["line"], x["column"]) for x in hits], [("Work.lean", 3, 15)]
        )
        self.assertIn("IO.Process.output", hits[0]["message"])

    def test_default_values_and_local_uses(self):
        text = """open IO.Process
def keep (panic : Nat) (n : Nat := panic) := n
def store (item := output) := item
def outer := let output := output; output
def pair := ((fun run : Nat => run) 5, run)
def under := (let run := 8; run, _root_.IO.Process.run)
def shadow (get! : Nat) := get! + 7
def live := sorry
def alias := «sorry»
"""
        rows = op_rows(source(text))
        self.assertCountEqual(
            [(x["rule"], x["line"], x["column"]) for x in rows],
            [
                ("SEC004", 3, 20),
                ("SEC004", 4, 28),
                ("SEC004", 5, 40),
                ("SEC004", 6, 34),
                ("COR001", 8, 13),
            ],
        )

    def test_recursive_name_is_this_declaration(self):
        text = "namespace IO.FS\ndef removeFile (n : Nat) := removeFile n\nend IO.FS\n"
        self.assertEqual(op_rows(source(text)), [])

    def test_temporary_open_and_parameter_have_local_scope(self):
        text = "open IO.Process in\ndef outside (run : Nat) := run\ndef again := run\n"
        self.assertEqual(op_rows(source(text)), [])

    def test_proof_names_do_not_reach_reports(self):
        text = """open IO.FS renaming removeFile → localEvidenceOnly
def selected : Nat := by
  have h : localEvidenceOnly = IO.FS.removeFile := rfl
  exact 5
"""
        result = source(text)
        self.assertFalse(op_rows(result))
        for kind in ["json", "sarif", "html", "markdown", "text"]:
            self.assertNotIn("localEvidenceOnly", render(result, kind))


@unittest.skipUnless(shutil.which("lean"), "requires Lean")
class TrustedOperations(unittest.TestCase):
    def test_checked_numbers(self):
        check_controls(self, evaluate)

    def test_checked_names(self):
        check_references(self, evaluate, "compiler")

    def test_checked_accessors(self):
        check_accessors(self, evaluate, "compiler")

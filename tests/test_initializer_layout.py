"""Nested term bindings must not escape into sibling lines."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

INTRODUCTIONS = (
    "let start := 2; let {name} := {value}; {end}",
    "have start : Nat := 2; let {name} := {value}; {end}",
    "(let start := 2; let {name} := {value}; {end})",
    "\n    let start := 2; let {name} := {value}; {end}",
    "let n := 1; let start := n + 1; let {name} := {value}; {end}",
    "let start := (let k := 2; k); let {name} := {value}; {end}",
    "let start := let k := 2; k; let {name} := {value}; {end}",
    "let start := 2; let {name} := {value}; let later := {end}; later",
)


def build(separator="\n  "):
    lines = ["def fee : Nat := 9"]
    expected = {}
    checks = []
    for i, variant in enumerate(INTRODUCTIONS):
        cases = {
            "charge": ("fee", "start", "fee", "partialCost + fee"),
            "verified": ("Check", "Nat", "start", "let _h := (sorry : Check)\n  partialCost"),
            "missing": ("Check", "True", "start", "(show Check by exact sorry)"),
            "builtin": ("True", "Nat", "(start : True)", "let _h := (sorry : True)\n  partialCost"),
            "value": ("Nat", "True", "start", "let _n := (sorry : Nat)\n  partialCost"),
        }
        for tag, (name, value, end, result) in cases.items():
            title = f"{tag}{i}"
            lines.append(f"def {title} : Nat :=")
            if name == "Check":
                lines.append("  let Check := " + ("Nat" if tag == "missing" else "True"))
            expr = variant.format(name=name, value=value, end=end)
            space = "" if expr.startswith("\n") else " "
            lines.append(f"  let partialCost :={space}{expr}{separator}{result}")
            expected[title] = ["fee"] if tag == "charge" else []
            if tag not in {"missing", "value"}:
                checks.append(f"#guard {title} == {11 if tag == 'charge' else 2}")
    return "\n".join(lines + checks) + "\n", expected


class InitializerLayout(unittest.TestCase):
    def compare(self, reader, separator):
        text, links = build(separator)
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        errors = [
            (f["declaration"], f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        target = []
        name = ""
        for i, line in enumerate(text.splitlines(), 1):
            if line.startswith("def "):
                name = line.split()[1]
            if "sorry" in line and name.startswith(("missing", "value")):
                target.append((name, i, line.index("sorry") + 1, "COR001"))
        self.assertEqual(errors, target)
        actual = {r["name"]: r["references"] for r in report["files"][0]["declarations"]}
        self.assertEqual(actual, {"fee": [], **links})

    def test_source(self):
        for sep in ("\n  ", "; "):
            with self.subTest(sep=sep):
                self.compare(lambda text: assess({"Travel.lean": text}), sep)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        for sep in ("\n  ", "; "):
            with self.subTest(sep=sep):
                self.compare(evaluate, sep)

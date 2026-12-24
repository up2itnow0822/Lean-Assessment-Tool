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


RETURNED = (
    "show {domain} from have size := sorry; size",
    "show {domain} from (have size := sorry; size)",
    "(show {domain} from (have size := sorry; size))",
    "show {domain} from ((have size := sorry; size))",
    "show {domain} from (have size : {domain} := sorry; size)",
    "(have size := sorry; size : {domain})",
    "show {domain} from (have size := sorry; (size))",
)


def returned_values():
    lines = []
    target = []
    for i, form in enumerate(RETURNED):
        for j, sep in enumerate(("; ", "\n  ")):
            for domain in ("Nat", "True"):
                title = f"load{domain}{i}_{j}"
                value = form.format(domain=domain)
                lines.append(f"def {title} : Nat :=")
                if domain == "Nat":
                    line = f"  let amount := {value}{sep}amount"
                    target.append((len(lines) + 1, line.index("sorry") + 1, "COR001"))
                else:
                    line = f"  let _h := {value}{sep}4\n#guard {title} == 4"
                lines.extend(line.splitlines())
    return "\n".join(lines) + "\n", target


class ReturnedValues(unittest.TestCase):
    def compare(self, reader):
        self.verify(reader, returned_values)
        self.verify(reader, in_context)

    def verify(self, reader, build_case):
        text, target = build_case()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        self.assertEqual(actual, target)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)

    def test_positions(self):
        self.compare(lambda text: assess({"Charges.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)


CONTEXTS = (
    "if b then VALUE else 0",
    "if b then 0 else VALUE",
    "match b with | true => VALUE | false => 0",
    "match b with | true => 0 | false => VALUE",
    "let n := VALUE; n",
    "let n := VALUE\n  n",
    "if b then\n    VALUE\n  else 0",
    "let n :=\n    VALUE\n  n",
)
BODIES = (
    ("show Nat from (have size := sorry; size)", True),
    ("show Nat from have size := sorry; size", True),
    ("show Nat from (have _ok : True := sorry; 4)", False),
    ("show Nat from (have size := 4; size)", False),
)


def in_context():
    text = []
    target = []
    for i, branch in enumerate(CONTEXTS):
        for j, (expr, data) in enumerate(BODIES):
            for k, value in enumerate([expr, f"({expr})"]):
                name = f"case{i}_{j}_{k}"
                text.append(f"def {name} (b : Bool) : Nat :=")
                for line in ("  " + branch.replace("VALUE", value)).splitlines():
                    text.append(line)
                    if data and "sorry" in line:
                        target.append((len(text), line.index("sorry") + 1, "COR001"))
                if not data:
                    text.append(f"#guard {name} true == {0 if i in (1, 3) else 4}")
    return "\n".join(text) + "\n", target


WITNESSES = (
    "show True from have size := sorry; size",
    "show True from have size : True := sorry; size",
    "show True from (have size := sorry; size)",
    "show ∀ n : Nat, n = n from have size := sorry; size",
    "show ∀ n : Nat, n = n from sorry",
    "show ∃ n : Nat, n = 1 from sorry",
    "show True from let size := sorry; size",
    "show True from if b then sorry else sorry",
    "show True from match b, b with | true, _ => sorry | _, _ => sorry",
)


class ProofContinuations(unittest.TestCase):
    def compare(self, reader):
        lines = ["def size : Nat := 8"]
        expected = {"size": []}
        for i, proof in enumerate(WITNESSES):
            for j, sep in enumerate(("; ", "\n  ")):
                for k, term in enumerate(("3", "size")):
                    name = f"read{i}_{j}_{k}"
                    lines.extend(
                        [
                            f"def {name} (b : Bool) : Nat :=",
                            f"  let _h := {proof}{sep}{term}",
                            f"#guard {name} false == {8 if k else 3}",
                        ]
                    )
                    expected[name] = ["size"] if k else []
        report = reader("\n".join(lines) + "\n")
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(report["summary"]["uncertain_regions"])
        self.assertFalse([f["line"] for f in report["findings"] if f["severity"] == "error"])
        units = report["files"][0]["declarations"]
        self.assertEqual({r["name"]: r["references"] for r in units}, expected)

    def test_source(self):
        self.compare(lambda text: assess({"Lengths.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.compare(evaluate)


INITIALIZERS = (
    "let amount := let k := 2; ANCHOR",
    "let amount := (let k := 2; ANCHOR)",
    "let prep := fun (k : Nat) => ANCHOR; let amount := prep 2",
    "let prep := fun k => let n := 2; ANCHOR; let amount := prep 2",
    "let amount := if b then let k := 2; ANCHOR else 2",
    "let amount := match b with | false => 2 | true => let k := 2; ANCHOR",
    "let amount := let v := let k := 2; ANCHOR; v",
)
ROLES = (
    ("let baseFee := k; baseFee", "amount + baseFee"),
    ("let True := Nat; (k : True)", "let _w := (sorry : True); amount"),
    ("let Nat := True; k", "let _v := (sorry : Nat); amount"),
)


def nested():
    lines = ["def baseFee : Nat := 9"]
    expected = {"baseFee": []}
    target = []
    for i, form in enumerate(INITIALIZERS):
        for j, (expr, tail) in enumerate(ROLES):
            body = form.replace("ANCHOR", expr)
            for k, lead in enumerate((" ", "\n  ")):
                for m, sep in enumerate(("; ", "\n  ")):
                    name = f"tariff{i}_{j}_{k}_{m}"
                    text = f"def {name} (b : Bool) : Nat :={lead}{body}{sep}{tail}"
                    lines.extend(text.splitlines())
                    expected[name] = [] if j else ["baseFee"]
                    if j == 2:
                        target.append((len(lines), lines[-1].index("sorry") + 1, "COR001"))
                    else:
                        lines.append(f"#guard {name} true == {2 if j else 11}")
    return "\n".join(lines) + "\n", expected, target


class NestedBoundaries(unittest.TestCase):
    def compare(self, reader):
        text, expected, target = nested()
        report = reader(text)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        actual = [
            (f["line"], f["column"], f["rule"])
            for f in report["findings"]
            if f["severity"] == "error"
        ]
        self.assertEqual(actual, target)
        self.assertFalse(report["summary"]["uncertain_regions"])
        units = report["files"][0]["declarations"]
        self.assertEqual({r["name"]: r["references"] for r in units}, expected)

    def test_source(self):
        self.compare(lambda text: assess({"Charges.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.compare(evaluate)

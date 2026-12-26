"""Follow tactic results in data inputs while keeping adjacent proof terms private."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_recursive_blocks import source
from .test_signature_order import locations, references

HEADER = """set_option linter.unusedVariables false
def auditCode := 17
def unitPrice := 8
def charge (amount : Nat) (signed : True) : Nat := amount
def eligible (n : Nat) := n == 1
def readCost (amount : Option Nat) := amount.getD 0
"""
# Keep the process API as an unused function value. No process is started.
VALUE = "by let _charged := IO.Process.output; exact unitPrice + sorry"
STAMP = "(by let _proofNote := IO.Process.output; let _tag := auditCode; exact sorry)"
AMOUNTS = (
    "let n := 1; VALUE",
    "let n := 1; let m := n; VALUE",
    "have n := 1; VALUE",
    "have ok : True := STAMP; VALUE",
    "if fast then (VALUE) else 0",
    "if h : fast then (VALUE) else 0",
    "if let some _ := some fast then (VALUE) else 0",
    "bif fast then (VALUE) else 0",
    "if !fast then 0 else let n := 1; VALUE",
    "let n := 1; if fast then (VALUE) else n",
    "let eligible (_ : True) := true; if eligible STAMP then (VALUE) else 0",
    "ite fast (VALUE) 0",
    "let ite (_ : Bool) (_ : True) (n : Nat) := n; ite fast STAMP (VALUE)",
    "show Nat from let n := 1; VALUE",
    "show _ by exact (VALUE)",
    "match fast with | true => (VALUE) | false => 0",
    "match fast with | false => 0 | true => (let n := 1; VALUE)",
    "by exact (match fast with | true => (VALUE) | false => 0)",
    "let n := 1; by refine (VALUE)",
    "let n := 1; by { exact (VALUE) }",
    "let x : Nat := (let n := 1; VALUE); x",
    "let x : Nat := if fast then (VALUE) else 0; x",
    "let x : Nat := by { exact (if fast then (VALUE) else 0) }; x",
    "readCost (do return (let n := 1; VALUE))",
    # Both the later proof and the call need their own complete boundaries.
    "let n := " * 96
    + "1"
    + "; n" * 95
    + "; let signed : True := let _proofNote := IO.Process.output; STAMP; charge (VALUE) signed",
)
STAMPS = (
    "let n := 1; STAMP",
    "if fast then STAMP else True.intro",
    "show True from STAMP",
    "match fast with | true => STAMP | false => True.intro",
)


DEPTHS = (1, 2, 3)


def nested(stamp, value):
    """The inner match supplies a subject. Only the last row supplies the charge."""
    evidence = stamp.replace("exact sorry", "exact show True from sorry")
    amount = value.replace("exact unitPrice", "exact show Nat from unitPrice")
    for depth in DEPTHS:
        for name, term, typ, fallback, result in (
            ("signed", evidence, "True", "True.intro", f"_ => ({value})"),
            ("cost", amount, "Nat", "0", "price => (by exact price)"),
        ):
            rows = [
                f"def {name}{depth} (fast : Bool) :=",
                "  charge (" + "match " * (depth + 1) + "fast, fast with",
                f"    | true, _ => ({term})",
                f"    | false, _ => {fallback}",
            ]
            for _ in range(depth - 1):
                rows.extend(["    with", f"    | _ => (({term}) : {typ})"])
            rows.extend(["    with", f"    | {result}) True.intro"])
            yield f"{name}{depth}", rows


def invoices(stamp, *, fixed=False):
    lines: list[str] = []
    lines.extend(HEADER.splitlines())
    value = VALUE.replace("sorry", "3") if fixed else VALUE
    expected = []
    sensitive = []
    for i, amount in enumerate(AMOUNTS):
        written = STAMPS[i % len(STAMPS)]
        args = f"({amount}) ({written})" if i % 2 else f"(signed := {written}) (amount := {amount})"
        name = f"coût{i}"
        line = f"def {name} (fast : Bool) := charge " + args.replace("STAMP", stamp).replace(
            "VALUE", value
        )
        lines.append(line)
        start = line.index(value) + 1
        sensitive.append((len(lines), start + value.index("IO.Process.output")))
        if fixed:
            lines.append(f"#guard {name} true == 11")
        else:
            expected.append((len(lines), start + value.index("sorry")))
    for name, rows in nested(stamp, value):
        for line in rows:
            lines.append(line)
            if "_charged" in line:
                sensitive.append((len(lines), line.index("IO.Process.output") + 1))
                if not fixed:
                    expected.append((len(lines), line.index("sorry") + 1))
        if fixed:
            lines.append(f"#guard {name} true == 11")
    return "\n".join(lines) + "\n", expected, sensitive


CONTROLS = (
    HEADER
    + """def withinLimit (n : Fin 4) := n.val
def direct := withinLimit ((by let _proofNote := IO.Process.output; let _t := auditCode; exact show 2 + 2 = 4 from sorry) ▸ (1 : Fin (2 + 2)))
def localCost :=
  let n : Fin 4 := (by let _proofNote := IO.Process.output; let _t := auditCode; exact show 2 + 2 = 4 from sorry) ▸ (1 : Fin (2 + 2))
  charge n.val True.intro
def inner (b : Bool) :=
  charge (match match b with
    | true => (by let _proofNote := IO.Process.output; let _t := auditCode; exact show True from sorry)
    | false => True.intro
    with
    | _ => (by exact unitPrice)) True.intro
#guard direct == 1
#guard localCost == 1
#guard inner true == 8
"""
)


class ValueInputs(unittest.TestCase):
    def inspect(self, report, expected, sensitive):
        self.assertEqual(locations(report), expected)
        actual = [(f["line"], f["column"]) for f in report["findings"] if f["rule"] == "SEC004"]
        self.assertEqual(actual, sensitive)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse(any("auditCode" in names for names in references(report).values()))
        for fmt in ("json", "text", "markdown", "html", "sarif"):
            self.assertNotIn("_proofNote", render(report, fmt))

    def exercise(self, read):
        before = None
        for stamp, fixed in (("True.intro", False), (STAMP, False), (STAMP, True)):
            text, holes, sensitive = invoices(stamp, fixed=fixed)
            report = read(text, before)
            self.inspect(report, holes, sensitive)
            self.assertEqual(gate(report, fail_on="error")["passed"], before is not None)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            links = references(report)
            for i in range(len(AMOUNTS)):
                self.assertIn("unitPrice", links[f"coût{i}"])
            for depth in DEPTHS:
                for name in ("signed", "cost"):
                    self.assertEqual(links[f"{name}{depth}"], ["charge", "unitPrice"])
            if fixed:
                self.assertEqual(report["summary"]["checks"], len(AMOUNTS) + 2 * len(DEPTHS))
            elif before:
                self.assertEqual(report["score"], before["score"])
                self.assertEqual(report["comparison"]["retained"], len(before["findings"]))
                self.assertEqual(report["comparison"]["new"], 0)
            before = report
        controls = read(CONTROLS)
        self.inspect(controls, [], [])
        self.assertEqual(controls["summary"]["checks"], 3)
        self.assertIn("unitPrice", references(controls)["inner"])

    def test_source(self):
        self.exercise(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.exercise(evaluate)

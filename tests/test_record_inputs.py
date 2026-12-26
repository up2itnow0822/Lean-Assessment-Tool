"""Keep the expected type local to each constructor in a data expression."""

import re
import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

HEADER = """def accountID : Nat := 17
structure Batch where
  size : Nat
  ready : True
  deriving Inhabited
structure Accepted where
  valid : True
  count : Nat
structure Package where
  batch : Batch
def issue (b : Batch) : Accepted := ⟨b.ready, b.size⟩
def acquire (k : Nat) : Batch := ⟨k, True.intro⟩
def amount (b : Batch) := b.size
def sizes (xs : List Batch) := (xs.map amount).sum
def allow (_b : {ok : True // True}) := 6
def admitBatch (_b : Subtype (fun _ : True => True)) := 6
"""
# Only values are needed here. None of the cases invoke the operation.
OP = "IO.Process.output"
PROOF = "(let _privateEntry := accountID; sorry)"
VALUE = "(by exact sorry)"
OK = "True.intro"
SENSITIVE_PROOF = f"(let _privateEntry := {OP}; {OK})"
SENSITIVE_VALUE = f"(let _inspect := {OP}; 6)"


def terms():
    for expr in (
        "if true then T else acquire 0",
        "match true with | true => T | false => acquire 0",
        "let n := V; ⟨n, P⟩",
        "by exact T",
        "by refine T",
        "(T : Batch)",
        "show Batch from T",
        "{ size := V, ready := P }",
        "{ (acquire 3) with ready := P, size := V }",
        ".mk V P",
    ):
        yield "issue (" + expr + ")", "Accepted", ".count"
    yield "sizes [acquire 0, T]", "Nat", ""
    yield "amount (⟨V, P⟩ : Batch)", "Nat", ""
    yield "{ batch.size := V, batch.ready := P }", "Package", ".batch.size"
    yield "⟨T⟩", "Package", ".batch.size"
    yield "⟨V, P⟩", "{n : Nat // True}", ".val"
    yield "⟨V, P⟩", "Subtype (fun _ : Nat => True)", ".val"
    yield "((#[T] : Array Batch)[0]!).size", "Nat", ""
    yield "([T] : List Batch).headD (acquire 0) |>.size", "Nat", ""
    yield "(show Array Batch from #[T])[0]!.size", "Nat", ""
    yield "(#v[T] : Vector Batch 1)[0].size", "Nat", ""
    yield "allow ⟨P, P⟩ + V - 6", "Nat", ""
    yield "admitBatch (⟨P, P⟩ : Subtype (fun _ : True => True)) + V - 6", "Nat", ""


def examples(value, proof, checks=False, *, header=HEADER, cases=terms):
    lines: list[str] = [*header.splitlines()]
    slots = {"T": f"⟨{value}, {proof}⟩", "P": proof, "V": value}
    expected = []
    for k, (expr, typ, field) in enumerate(cases()):
        name = f"sample{k}"
        expr = re.sub(r"\b[TPV]\b", lambda m: slots[m[0]], expr)
        annotation = f" : {typ}" if typ else ""
        lines.append(f"def {name}{annotation} := {expr}")
        if value in (VALUE, SENSITIVE_VALUE):
            needle = "sorry" if value == VALUE else OP
            expected.append((len(lines), lines[-1].index(value) + value.index(needle) + 1))
        if checks:
            lines.append(f"#guard ({name}{field}) == 6")
    return "\n".join(lines) + "\n", expected


class RecordInputs(unittest.TestCase):
    def check_text(self, r):
        self.assertEqual(r["summary"]["uncertain_regions"], 0)
        self.assertFalse(any("accountID" in refs for refs in references(r).values()))
        for fmt in ("text", "markdown", "json", "html", "sarif"):
            self.assertNotIn("_privateEntry", render(r, fmt))

    def check_holes(self, read):
        clean_text, _ = examples("6", OK, True)
        clean = read(clean_text)
        self.assertEqual(locations(clean), [])
        self.assertEqual(clean["summary"]["checks"], len(list(terms())))
        draft, expected = examples(VALUE, PROOF)
        broken = read(draft, baseline=clean)
        self.assertEqual(locations(broken), expected)
        self.assertFalse(gate(broken, fail_on="error")["passed"])
        self.check_text(broken)
        repair = read(examples("6", PROOF)[0], baseline=broken)
        self.assertTrue(gate(repair, fail_on="error")["passed"])
        self.assertEqual(locations(repair), [])
        self.check_text(repair)
        resolved = repair["comparison"]["resolved_findings"]
        self.assertEqual(sum(v["rule"] == "COR001" for v in resolved), len(expected))

    def check_security(self, read):
        for value, proof in (("6", SENSITIVE_PROOF), (SENSITIVE_VALUE, OK)):
            program, expected = examples(value, proof, True)
            r = read(program)
            self.assertEqual(locations(r), [])
            self.assertEqual(r["summary"]["checks"], len(list(terms())))
            self.assertEqual(gate(r, thresholds={"security": 100})["passed"], not expected)
            reported = [(f["line"], f["column"]) for f in r["findings"] if f["rule"] == "SEC004"]
            self.assertEqual(reported, expected)
            self.check_text(r)

    def test_source(self):
        self.check_holes(source)
        self.check_security(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_holes(evaluate)
        self.check_security(evaluate)

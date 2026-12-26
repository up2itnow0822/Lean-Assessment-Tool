"""Pending getters keep the field order of their collection's element."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_inputs import OK, PROOF, SENSITIVE_PROOF, SENSITIVE_VALUE, VALUE, examples
from tests.test_signature_order import locations, references

HEADER = """def accountID : Nat := 17
structure Charge where
  amount : Nat
  signed : True
  deriving Inhabited
structure Receipt where
  valid : True
  count : Nat
  deriving Inhabited
def charges : List Charge := []
def receipts : List Receipt := []
def stack : Array Charge := #[]
def boxes : Vector Charge 0 := #v[]
def pending : Option Charge := none
def entries : Array (Option Charge) := #[pending]
def reserve := charges.headD
def finalCharge := charges.getLastD
def fromArray := stack.getD
def atZero := boxes.getD 0
def nextCharge := pending.getD
def defer (xs : List Charge) := xs.headD
def selectAt (xs : Array Charge) := xs.getD
def later := fun (xs : Option Charge) => xs.getD
def verifyOne (x : Charge) : Option Charge := some x
def single (x : Charge) : List Charge := [x]
def convert (x : Receipt) : Charge := ⟨x.count, x.valid⟩
instance : Coe Receipt Charge := ⟨convert⟩
def emptyBill : Charge := ⟨0, True.intro⟩
def emptyReceipt : Receipt := ⟨True.intro, 0⟩
def ledger : List (Receipt × Charge) := []
def getPair := ledger.headD
def booked : List (Receipt × Charge) := [(emptyReceipt, emptyBill)]
def rowAt := booked.get
def firstRow := booked.head
"""


def getters():
    for call in (
        "reserve",
        "finalCharge",
        "fromArray 1",
        "atZero",
        "nextCharge",
        "defer charges",
        "selectAt stack 1",
        "later pending",
        "charges.headD",
        "List.headD charges",
        "stack.getD 1",
        "(charges |>.headD)",
        "(charges |> List.headD)",
        "(charges |> List.reverse).headD",
        "charges[0]?.getD",
        "entries[0]!.getD",
        "(pending.map id).getD",
        "(charges.map (fun x => id x)).headD",
        "(charges.filterMap verifyOne).headD",
        "(charges.flatMap single).headD",
        "((fun (xs : Array Charge) => xs.getD) stack 0)",
    ):
        yield f"{call} T", "", ".amount"
        yield f"({call}) T", "Charge", ".amount"
        yield f"{call} <| T", "Charge", ".amount"
        yield f"T |> {call}", "", ".amount"
        yield f"let saved := {call}; saved T", "Charge", ".amount"


def paired_inputs():
    for call in ("getPair", "let getPair := ledger.headD; getPair"):
        yield f"{call} (⟨P, V⟩, emptyBill)", "Receipt × Charge", ".1.count"
        yield f"{call} (emptyReceipt, T)", "Receipt × Charge", ".2.amount"
    yield "Prod.map convert id (⟨P, V⟩, emptyBill)", "Charge × Charge", ".1.amount"
    yield "Prod.map id convert (emptyBill, ⟨P, V⟩)", "Charge × Charge", ".2.amount"
    # The input to get is a finite index. The input to head is a proof.
    # Neither takes the pair's layout.
    proof = "(let _privateEntry := IO.Process.output; by decide)"
    yield f"(rowAt ⟨0, {proof}⟩).1.count + V", "Nat", ""
    yield f"(firstRow {proof}).2.amount + V", "Nat", ""


def layouts():
    yield from getters()
    yield from paired_inputs()
    for expr in (
        "let saved := stack.getD; let ready := saved 2; ready T",
        "let saved := stack.getD; saved (v₀ := T) (i := 0)",
        "let saved := charges.headD; T |> saved",
        "reserve (fallback := T)",
        "let charges := receipts; reserve T",
        "let reserve := receipts.headD; let reserve := charges.headD; reserve T",
        "#[T].toList.head!",
        "[T].reverse.head!",
        "[T].toArray[0]!",
        "let xs := [T]; xs.head!",
        "let xs := #[T]; xs.toList.reverse.head!",
        "let x := T; id x",
        "(fun value => value) T",
        "reserve { signed := P, amount := V }",
        "let saved := charges.headD; saved (.mk V P)",
    ):
        yield expr, "Charge", ".amount"
    for expr in (
        "[T].map (fun x => id x)",
        "[T].map (fun (x : Charge) => x)",
        "[T].map (fun x => let saved := x; saved)",
        "[T].map (fun «entry» => id «entry»)",
        "[T].map (fun x => let y := x; id y)",
        "[T].map (fun x => let y := id x; id y)",
        "[T].map (fun x => let id := _root_.id (α := Charge); id x)",
        "[⟨P, V⟩].map convert",
        "[⟨P, V⟩].map (fun (x : Receipt) => convert x)",
        "[⟨P, V⟩].map (fun x => let y := x; convert y)",
        "[⟨P, V⟩].map (fun x => let id := convert; id x)",
        "[⟨P, V⟩].map (fun x => let id := convert; x |> id)",
        "let id := convert; [⟨P, V⟩].map (fun x => id x)",
    ):
        yield expr, "List Charge", ".head!.amount"
    # A conversion after selection changes the result type. The fallback
    # still has the opposite field order to the resulting Charge.
    for expr in (
        "receipts.headD ⟨P, V⟩",
        "(receipts.headD) ⟨P, V⟩",
        "⟨P, V⟩ |> (receipts.map id).headD",
        "let saved := receipts.headD; saved ⟨P, V⟩",
        "let xs := [⟨P, V⟩]; convert xs.head!",
        "let id := convert; let x := ⟨P, V⟩; id x",
        "let x := ⟨P, V⟩; id (α := Receipt) x",
        "(fun value => @id Receipt value) ⟨P, V⟩",
    ):
        yield expr, "Charge", ".amount"
    yield "let reserve := receipts.headD; reserve ⟨P, V⟩", "Receipt", ".count"


def programs(value, proof, checks=False):
    return examples(value, proof, checks, header=HEADER, cases=layouts)


LOCAL = """structure Parcel where
  count : Nat
def Parcel.charge (p : Parcel) (_ok : True) (fee : Nat) := p.count * fee
def totals (incoming : Array Parcel) : Array Nat := Id.run do
  let selected := firstTwo incoming
  let amounts := selected.map (·.charge (by exact sorry) (by exact sorry))
  return amounts
where
  firstTwo (xs : Array Parcel) : Array Parcel := xs.take 2
def grouped (incoming : List Parcel) : List Nat := Id.run do
  let selected := (firstTwo) incoming
  let amounts := selected.map (·.charge (by exact sorry) (by exact sorry))
  return amounts
where
  firstTwo (xs : List Parcel) : List Parcel := xs.take 2
"""


class RecordFallbacks(unittest.TestCase):
    def check_helper(self, read):
        # A where helper can have a known result and no stored parameter layouts.
        draft = read(LOCAL)
        self.check_roles(draft, [(6, 68), (12, 68)])
        self.assertIn("Parcel.charge", references(draft)["grouped"])
        self.assertIn("Parcel.charge", references(draft)["totals"])
        self.assertFalse(gate(draft, fail_on="error")["passed"])
        fixed = LOCAL.replace(f"{VALUE} {VALUE}", "True.intro 7")
        fixed += "#guard totals #[⟨2⟩, ⟨4⟩, ⟨6⟩] == #[14, 28]\n"
        fixed += "#guard grouped [⟨2⟩, ⟨4⟩, ⟨6⟩] == [14, 28]\n"
        after = read(fixed, draft)
        self.check_roles(after, [])
        self.assertTrue(gate(after, fail_on="error")["passed"])
        self.assertEqual(after["summary"]["checks"], 2)

    def check_roles(self, report, expected):
        hits = [
            (f["line"], f["column"])
            for f in report["findings"]
            if f["rule"] in {"COR001", "SEC004"}
        ]
        self.assertEqual(hits, expected)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertFalse(any("accountID" in refs for refs in references(report).values()))
        self.assertFalse(any(f["rule"] == "COR011" for f in report["findings"]))
        for fmt in ("text", "markdown", "json", "html", "sarif"):
            self.assertNotIn("_privateEntry", render(report, fmt))

    def verify(self, read):
        draft, expected = programs(VALUE, PROOF)
        broken = read(draft)
        self.assertEqual(locations(broken), expected)
        self.check_roles(broken, expected)
        self.assertFalse(gate(broken, fail_on="error")["passed"])
        repair = read(programs("6", OK, True)[0], broken)
        self.check_roles(repair, [])
        self.assertTrue(gate(repair, fail_on="error")["passed"])
        self.assertEqual(repair["summary"]["checks"], len(expected))
        resolved = repair["comparison"]["resolved_findings"]
        self.assertEqual(sum(f["rule"] == "COR001" for f in resolved), len(expected))
        # Both variants refer to the process API as a value. Neither runs it.
        private = read(programs("6", SENSITIVE_PROOF, True)[0], repair)
        self.check_roles(private, [])
        self.assertEqual(private["score"], repair["score"])
        self.assertEqual(references(private), references(repair))
        operation, sites = programs(SENSITIVE_VALUE, OK, True)
        result = read(operation, repair)
        self.check_roles(result, sites)
        self.assertEqual(locations(result), [])
        self.assertFalse(gate(result, thresholds={"security": 100})["passed"])

    def test_source(self):
        self.verify(source)
        self.check_helper(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)
        self.check_helper(evaluate)

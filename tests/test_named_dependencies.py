"""Named inputs constrained by types that themselves depend on earlier arguments."""

import shutil
import unittest

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_function_defaults import DATA, PROOF
from .test_signature_order import locations, references

PROJECTION = """set_option linter.unusedVariables false
def dispatch (capacity : Nat) (slot : Fin capacity) (valid : slot.val < 3)
    (paid : True) : Nat := capacity + slot.val
def receipt : Nat := 1
def cost : Nat :=
  let issue := dispatch (valid := (by decide : (1 : Fin 4).val < 3))
  issue (by let _receiptTrace := receipt; exact sorry)
#guard cost == 5
"""

ANNOTATIONS = """set_option linter.unusedVariables false
def price (n : Nat) (k : Nat := n) (valid : k = k) (paid : True) := 8
def receipt (n : True) (k : optParam True n) (valid : k = k) (amount : Nat) := 8
def marked (n : Nat) (k : Nat := n) (valid : k < 10) (paid : True) := 8
def fixed (n : Nat) (k : Nat := n) (valid : @Eq Nat k k) (paid : True) := 8
def flat (n : Nat) (k : Nat := n) (valid : Nat.succ k = Nat.succ k) (paid : True) := 8
def direct : Nat :=
  let use := price (k := 7)
  use (by exact sorry) rfl True.intro
def indirect : Nat :=
  let use := price (valid := (rfl : 7 = 7))
  use (by let _receiptTrace := 4; exact sorry)
def ticket : Nat :=
  let use := receipt (k := True.intro)
  use (by let _receiptTrace := 4; exact sorry) rfl 7
def paid : Nat :=
  let use := receipt (valid := (rfl : True.intro = True.intro))
  use (by exact sorry)
def valid : Nat :=
  let use := marked (valid := (by decide : 6 < 10))
  use (by let _receiptTrace := 4; exact sorry)
def written : Nat :=
  let use := fixed (valid := rfl)
  use (by exact sorry) True.intro
def named : Nat :=
  let use := flat (valid := rfl)
  use (by exact sorry) True.intro
def localCost : Nat :=
  let cost (n : Nat) (k : Nat := n) (valid : k = k) (paid : True) := 8
  let use := cost (valid := (rfl : 4 = 4))
  use (by let _receiptTrace := 4; exact sorry)
def localData : Nat :=
  let cost (n : True) (k : optParam True n) (valid : k = k) (amount : Nat) := 8
  let use := cost (valid := (rfl : True.intro = True.intro))
  use (by exact sorry)
#guard direct == 8
#guard indirect == 8
#guard ticket == 8
#guard paid == 8
#guard valid == 8
#guard written == 8
#guard named == 8
#guard localCost == 8
#guard localData == 8
"""

SLOT = "(valid := (rfl : (1 : Fin 4) = (1 : Fin 4)))"
CERT = "(rfl : True.intro = True.intro)"
PROOF_CHAIN = f"(valid := (rfl : {CERT} = {CERT}))"


def applications(head, supplied, explicit, extra, final):
    for expression in (
        f"{head} {supplied}",
        f"({head} {supplied})",
        f"id ({head} {supplied})",
        f"{head} {explicit} {supplied}",
        f"{head} {supplied} {explicit}",
        f"{head} {extra} {supplied}",
    ):
        yield f"let use := {expression}\n  use {final}"
    yield f"let use := {head}\n  let applyFee := use {supplied}\n  applyFee {final}"
    yield f"let use := {head} {supplied}\n  {final} |> use"
    yield f"({head} {supplied}) {final}"
    yield f"({head} {supplied}) <| {final}"


def decisions():
    yield "set_option linter.unusedVariables false"
    yield "def pay (size : Nat) (k : Fin size) (valid : k = k) (paid : True) := 8"
    yield "def fee (active : True) (ok : active = True.intro) (valid : ok = ok) (n : Nat) := 8"
    for name, forms in (
        ("proof", applications("pay", SLOT, "(size := 4)", "4", PROOF)),
        ("data", applications("fee", PROOF_CHAIN, "(active := True.intro)", "True.intro", DATA)),
    ):
        for i, body in enumerate(forms):
            yield f"def {name}{i} : Nat :=\n  {body}"
            yield f"#guard {name}{i} == 8"
    yield f"def proofOnly := pay {SLOT}"
    yield f"def amountOnly := fee {PROOF_CHAIN}"
    yield f"def a := proofOnly {PROOF}"
    yield f"def b := amountOnly {DATA}"
    yield "#guard a == 8"
    yield "#guard b == 8"


def long_calls(skips):
    marker = "(approved := (by " + "skip; " * skips + "trivial))"
    return f"""set_option linter.unusedVariables false
def price (n : Nat := 7) (approved : True) (ok : True) := n
def fee (ok : True := True.intro) (approved : True) (n : Nat) := 7
def getPrice := id (price {marker})
def getFee := (fee {marker})
def invoice := getPrice {PROOF}
def cost := getFee {DATA}
def total : Nat :=
  let applyFee := (fee {marker})
  applyFee {DATA}
def finalPrice : Nat :=
  let applyPrice := id (price {marker})
  applyPrice {PROOF}
#guard invoice == 7
#guard cost == 7
#guard total == 7
#guard finalPrice == 7
"""


class NamedDependencies(unittest.TestCase):
    def projection(self, reader):
        clean = PROJECTION.replace("let _receiptTrace := receipt; exact sorry", "trivial")
        before, after = reader(clean), reader(PROJECTION)
        self.assertEqual(locations(after), [])
        self.assertEqual(after["summary"]["checks"], 1)
        self.assertEqual(after["summary"]["uncertain_regions"], 0)
        self.assertEqual(references(after)["cost"], ["dispatch"])
        self.assertEqual(before["score"], after["score"])
        self.assertEqual(before["findings"], after["findings"])
        self.assertTrue(gate(after, fail_on="error")["passed"])
        for kind in ("json", "text", "html", "markdown", "sarif"):
            self.assertNotIn("_receiptTrace", render(after, kind))

    def compare(self, reader):
        code = "\n".join(decisions()) + "\n"
        holes = [
            (i, line.index(DATA) + DATA.index("sorry") + 1)
            for i, line in enumerate(code.splitlines(), 1)
            if DATA in line
        ]
        self.assertEqual(len(holes), 11)
        for text, expected in ((code, holes), (code.replace(DATA, "7"), [])):
            report = reader(text)
            self.assertEqual(locations(report), expected)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], 22)
            self.assertNotIn("_receiptTrace", render(report, "json"))
            self.assertEqual(gate(report, fail_on="error")["passed"], not expected)

    def defaults(self, reader):
        result = reader(ANNOTATIONS)
        self.assertEqual(locations(result), [(9, 17), (18, 17), (24, 17), (27, 17), (35, 17)])
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertEqual(result["summary"]["checks"], 9)
        self.assertNotIn("_receiptTrace", render(result, "json"))

    def length(self, reader):
        short, long = reader(long_calls(0)), reader(long_calls(80))
        self.assertEqual(locations(short), [(7, 30), (10, 22)])
        self.assertEqual(locations(short), locations(long))
        self.assertEqual(short["score"], long["score"])
        self.assertEqual(references(short), references(long))
        self.assertEqual(long["summary"]["uncertain_regions"], 0)
        self.assertEqual(long["summary"]["checks"], 4)
        self.assertNotIn("_receiptTrace", render(long, "json"))

    def test_source(self):
        def scan(code):
            return assess({"Dispatch.lean": code})

        self.projection(scan)
        self.compare(scan)
        self.length(scan)
        self.defaults(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.projection(evaluate)
        self.compare(evaluate)
        self.length(evaluate)
        self.defaults(evaluate)

    def test_exports_keep_the_remaining_argument_in_both_orders(self):
        library = f"""module
public def pay (n : Nat) (slot : Fin n) (valid : slot = slot) (_ok : True) := n
public def fee (ready : True) (ok : ready = True.intro) (valid : ok = ok) (n : Nat) := n
public def post := pay {SLOT}
public def keep := fee {PROOF_CHAIN}
"""
        client = f"""import Store
def total := post {PROOF}
def amount := keep {DATA}
#guard total == 4
"""
        files = [("Store.lean", library), ("Shop.lean", client)]
        for order in (files, reversed(files)):
            r = assess(dict(order))
            self.assertEqual(locations(r), [(3, 30)])
            self.assertEqual(r["summary"]["uncertain_regions"], 0)
            self.assertNotIn("_receiptTrace", render(r, "json"))

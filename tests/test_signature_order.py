"""A later binder must not change the meaning of an earlier argument."""

import shutil
import unittest
from itertools import product

from lean_assess.declaration_header import unification_hint
from lean_assess.engine import assess
from lean_assess.lexer import lex
from lean_assess.model import Source
from lean_assess.render import render

from .test_assertions import evaluate


def application(layout, typ, binder, data, marker):
    sort, final = ("Prop", "True") if data else ("Type", "Nat")
    params = f"(price : {typ} → Nat) ({binder} : {sort})"
    body = f"price ({marker})"
    call = f"(fun _ => 7) {final}"
    if layout == "top":
        return f" {params} : Nat := {body}", call
    if layout == "fun":
        return f" : Nat := (fun {params} => {body}) {call}", ""
    helper = f"total {params} : Nat := {body}"
    if layout == "where":
        return f" : Nat := total {call} where\n  {helper}", ""
    return f" : Nat := {layout} {helper}; total {call}", ""


def invoices():
    lines = [
        "set_option linter.unusedVariables false",
        "abbrev Pass := True",
        "abbrev Hours := Nat",
    ]
    expected = []
    links = {}
    layouts = ("top", "let", "let rec", "where", "fun")
    labels = ("Hours", "Pass")
    for i, (kind, form, tactic, data) in enumerate(
        product(layouts, range(3), (False, True), (False, True))
    ):
        name = f"invoice{i}"
        ty = labels[0 if data else 1]
        label = (ty, f"«{ty}»", "Other")[form]
        step = "exact sorry" if data else "let _proofBudget := 8; exact sorry"
        expression = f"by {step}" if tactic else "sorry"
        rhs, args = application(kind, ty, label, data, expression)
        lines.extend((f"def {name}" + rhs).splitlines())
        links[name] = [ty]
        if data:
            expected.append((len(lines), lines[-1].index("sorry") + 1))
        else:
            lines.append(f"#guard {name} {args} == 7")
    return "\n".join(lines) + "\n", expected, links


RESULTS = """set_option linter.unusedVariables false
def payable (fee : Nat → Nat) : (fee : True → Nat) → Nat := fun _ => fee (by exact sorry)
def insured (fee : True → Nat) : (fee : Nat → Nat) → Nat := fun _ => fee (by exact sorry)
#guard insured (fun _ => 5) (fun _ => 4) == 5

def count (p : Prop) : Nat :=
  let p := let unit := Nat; unit
  let read (fee : p → Nat) : Nat := fee (by exact sorry)
  read (fun _ => 5)

def settled (p : Type) : Nat :=
  let p := let unit := True; unit
  let read (fee : p → Nat) : Nat := fee (by exact sorry)
  read (fun _ => 5)
#guard settled Nat == 5

def due (price : Nat → Nat) (Nat : Prop) := price (by exact sorry)
def paid (price : True → Nat) (True : Type) := price (by exact sorry)
#guard paid (fun _ => 5) Nat == 5
"""


METHODS = """structure Entry where
  value : Nat
structure Record extends Entry where
  label : String
abbrev Entry.Key (_ : Entry) := Nat
section
variable (row : Entry)
def start (row : Entry) : row.Key := 0
def advance (row : Entry) (key : row.Key) : Nat := key + 1
end
def offset := 1
def localOnly (read : (offset : Nat) → Nat) := read 2
class Rate (α : Type) where
  amount : α
instance (priority := low) entryRate {row : Entry} : Rate row.Key := ⟨0⟩

def Entry.check (row : Entry) (_paid : True) (fee : Nat) := row.value + fee
def sample : Nat :=
  let rec charge (row : Entry) := row.check (by exact sorry) (by exact sorry)
  charge ⟨2⟩

def sampleWhere : Nat := charge ⟨4⟩ where
  charge (row : Entry) := row.check (by exact sorry) (by exact sorry)
def grouped : Nat := charge ⟨3⟩ where
  charge (row : Entry) := (row).check (by exact sorry) (by exact sorry)
"""


ORDERS = """structure Order where
  cost : Nat
structure Rebate where
  credit : Nat
def Order.charge (self : Order) (_p : True) (n : Nat) : Nat := self.cost + n
def Rebate.charge (self : Rebate) (n : Nat) (_p : True) : Nat := n - self.credit

def grouped (row : Order) : Nat := id (go row) where
  go x := (x).charge (by exact sorry) (by exact sorry)

def choose (row : Order) (other : Rebate) : Nat := go other where
  go row := row.charge (by exact sorry) (by exact sorry)

def combine (row : Order) (fee : Nat) : Nat := go fee row where
  go n row := row.charge (by exact sorry) (by exact sorry) + n

def shadow (row : Order) (other : Rebate) : Nat :=
  let row := other
  go row
where
  go row := row.charge 4 trivial

def overlap (a b : Order) : Nat := go a + go b where
  go x := x.charge trivial 2
"""


HINTS = """def origin := 3
def invoice := 5

unif_hint (x : Nat) where
  x =?= origin ⊢ Nat.add 3 x =?= 6

def service := 11

local unif_hint serviceHint (n : Nat) where
  n =?= origin
  |-
  Nat.add n 6 =?= 9

#guard invoice + service == 16
"""

PLAIN = """prelude
import Init.Prelude
def unif_hint (n : Nat) := n
def charge (n : Nat) :=
  unif_hint n
"""


FAMILIES = """set_option linter.unusedVariables false
structure Ticket (α : Type) where
  fee : α
abbrev Price (n : Nat) := Fin (n+1)
abbrev Cost := Price
def Item (n : Nat) : Type := Vector Nat n
def Paid (n : Nat) : Prop := n > 0
abbrev Eligible := Paid
def sell (f : Ticket Nat → Nat) (Ticket : Prop) := f (by exact sorry)
def charge (f : Price 3 → Nat) (Price : Prop) := f (by exact sorry)
def debit (f : Cost 2 → Nat) (Cost : Prop) := f (by exact sorry)
def bill (f : Item 3 → Nat) (Item : Prop) := f (by exact sorry)
def count (f : Ticket (List Nat) → Nat) := f (by exact sorry)
def check (f : Paid 3 → Nat) (Paid : Type) := f (by exact sorry)
def collect (f : Eligible 3 → Nat) (Eligible : Type) := f (by exact sorry)
#guard check (fun _ => 8) Nat == 8
#guard collect (fun _ => 8) Nat == 8
"""


def locations(report):
    return [(f["line"], f["column"]) for f in report["findings"] if f["severity"] == "error"]


def references(report):
    return {d["name"]: d["references"] for d in report["files"][0]["declarations"]}


class SignatureOrder(unittest.TestCase):
    def check_reader(self, reader):
        code, expected, links = invoices()
        report = reader(code)
        self.assertEqual(locations(report), expected)
        self.assertEqual(references(report), {"Pass": [], "Hours": [], **links})
        self.assertEqual(report["summary"]["checks"], 30)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        for form in ("json", "html", "markdown", "text", "sarif"):
            self.assertNotIn("_proofBudget", render(report, form))
        results = reader(RESULTS)
        self.assertEqual(
            locations(results),
            [
                (i, line.index("sorry") + 1)
                for i, line in enumerate(RESULTS.splitlines(), 1)
                if i in (2, 8, 17)
            ],
        )
        self.assertEqual(results["summary"]["checks"], 3)
        families = reader(FAMILIES)
        self.assertEqual(
            locations(families),
            [
                (i, line.index("sorry") + 1)
                for i, line in enumerate(FAMILIES.splitlines(), 1)
                if 9 <= i <= 13
            ],
        )
        self.assertEqual(families["summary"]["checks"], 2)
        self.assertEqual(families["summary"]["uncertain_regions"], 0)
        self.check_methods(reader)
        self.check_hints(reader)
        self.check_orders(reader)

    def check_orders(self, reader):
        report = reader(ORDERS)
        self.assertEqual(locations(report), [(9, 49), (12, 34), (15, 53)])
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        links = references(report)
        for unit in ("grouped", "combine"):
            self.assertEqual(links[unit], ["Order", "Order.charge"])
        self.assertEqual(links["choose"], ["Order", "Rebate", "Rebate.charge"])
        self.assertNotIn("Order.charge", links["shadow"])
        self.assertNotIn("Rebate.charge", links["overlap"])

    def check_methods(self, reader):
        methods = reader(METHODS)
        self.assertEqual(
            locations(methods),
            [
                (i, line.rindex("sorry") + 1)
                for i, line in enumerate(METHODS.splitlines(), 1)
                if "sorry" in line
            ],
        )
        graph = references(methods)
        self.assertEqual(graph["Record"], ["Entry"])
        for unit in ("advance", "start"):
            self.assertEqual(graph[unit], ["Entry", "Entry.Key"])
        self.assertEqual(graph["localOnly"], [])
        self.assertEqual(graph["entryRate"], ["Entry", "Entry.Key", "Rate"])
        for unit in ("sample", "sampleWhere", "grouped"):
            self.assertEqual(graph[unit], ["Entry", "Entry.check"])

    def check_hints(self, reader):
        hints = reader(HINTS)
        self.assertEqual(locations(hints), [])
        self.assertEqual(
            [(d["kind"], d["references"]) for d in hints["files"][0]["declarations"]],
            [
                ("def", []),
                ("def", []),
                ("unif_hint", ["origin"]),
                ("def", []),
                ("unif_hint", ["origin"]),
            ],
        )
        ordinary = reader(PLAIN)
        self.assertEqual(locations(ordinary), [])
        self.assertEqual(references(ordinary), {"unif_hint": [], "charge": ["unif_hint"]})

    def test_turnstile(self):
        for sep in ("|-", "⊢", "| -", "|/- x -/-", "def later := (⊢)"):
            code = f"unif_hint n where {sep} n ≟ 1"
            self.assertEqual(
                unification_hint(lex(Source("Hint.lean", code)).tokens, 0), sep in {"|-", "⊢"}
            )

    def test_source(self):
        self.check_reader(lambda text: assess({"Fees.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)

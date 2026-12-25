"""A term-local namespace can supply the result type of an assignment."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess

from .test_assertions import evaluate

PREAMBLE = """abbrev Within (x y : Nat) : Prop := x = y
def fee := 3
namespace Quant
abbrev Confirm := True
abbrev Amount := Nat
scoped infix:50 " ≛: " => Within
end Quant"""
ROLES = (
    ("True", "sorry", False),
    ("fee ≛: n", "sorry", False),
    ("Confirm", "sorry", False),
    ("Nat", "sorry", True),
    ("Amount", "sorry", True),
    ("Nat", "(have price := sorry; price)", True),
    ("∀ x : Nat, x = fee", "sorry", False),
    ("∃ x : Nat, x = fee", "sorry", False),
    ("Nat", "fee", True),
)
RESULTS = (
    "show TYPE from TERM",
    "(show TYPE from TERM)",
    "(TERM : TYPE)",
    "show TYPE by { exact TERM }",
)
SCOPES = (
    "open Quant in VAL",
    "open scoped Quant in VAL",
    "(open Quant in VAL)",
    "open Quant in open scoped Quant in VAL",
)
BINDINGS = (
    "let NAME := VAL; OUT",
    "let NAME := VAL\n  OUT",
    "\n  let NAME := VAL\n  OUT",
    "let NAME := (VAL); OUT",
    "have NAME := VAL; OUT",
)


def amounts():
    lines: list[str] = [*PREAMBLE.splitlines()]
    links = {}
    errors = []
    for i, j, k, m in product(*(range(len(t)) for t in (ROLES, RESULTS, SCOPES, BINDINGS))):
        domain, value, data = ROLES[i]
        if k == 1 and domain in {"Confirm", "Amount"}:
            # Opening just the syntax cannot bring an ordinary name into scope.
            continue
        shown = RESULTS[j].replace("TYPE", domain).replace("TERM", value)
        scoped = SCOPES[k].replace("VAL", shown)
        form = BINDINGS[m].replace("VAL", scoped)
        body = form.replace("NAME", "v" if data else "_proof").replace("OUT", "v" if data else "n")
        name = f"fees{i}_{j}_{k}_{m}"
        links[name] = ["fee"] if value == "fee" else []
        if domain == "Amount":
            links[name] = ["Quant.Amount"]
        gap = "" if body.startswith("\n") else " "
        start = len(lines)
        lines.extend(f"def {name} (n : Nat) : Nat :={gap}{body}".splitlines())
        if data and value != "fee":
            pos = next(t for t in range(start, len(lines)) if "sorry" in lines[t])
            errors.append((pos + 1, lines[pos].index("sorry") + 1, "COR001"))
        else:
            lines.append(f"#guard {name} 7 == {3 if data else 7}")
    return "\n".join(lines) + "\n", links, errors


PROOFS = (
    "have _ok : True := trivial",
    "have _ok : (∀ n : Nat, n = n) := fun _ => rfl",
    "have _ok : ∀ n : Nat, n = n := fun _ => rfl",
    "let _ok := show ∀ n : Nat, n = n from fun _ => rfl",
    "have _ok : ∃ n : Nat, n = 0 := ⟨0, rfl⟩",
    "let _ok := show ∃ n : Nat, n = 0 from ⟨0,rfl⟩",
    "let _ok := (show ∀ n : Nat, n = n from fun _ => rfl)",
    "have _ok : ∀ x : Nat, ∃ y : Nat, x = y := fun x => ⟨x, rfl⟩",
)
TAILS = (
    "decide ((sorry : Nat) ≛: n ∨ n = 0)",
    "decide (fee ≛: n ∨ n = 0)",
    "let _test := (sorry : fee ≛: n); true",
)


def witnesses():
    lines: list[str] = [*PREAMBLE.splitlines()]
    links = {}
    errors = []
    for i, j, k in product(range(len(PROOFS)), range(len(TAILS)), range(2)):
        name = f"check{i}_{j}_{k}"
        gap, sep = (" ", "; ") if k else ("\n  ", "\n  ")
        heading = f"def {name} (n : Nat) : Bool :={gap}open scoped Quant in{gap}"
        lines.extend(f"{heading}{PROOFS[i]}{sep}{TAILS[j]}".splitlines())
        links[name] = ["fee"] if j == 1 else []
        if j == 0:
            errors.append((len(lines), lines[-1].index("sorry") + 1, "COR001"))
        else:
            lines.append(f"#guard {name} 3")
    return "\n".join(lines) + "\n", links, errors


class OpenResults(unittest.TestCase):
    def compare(self, reader):
        for build, size, count in ((amounts, 680, 220), (witnesses, 48, 16)):
            with self.subTest(build.__name__):
                text, links, target = build()
                self.assertEqual((len(links), len(target)), (size, count))
                report = reader(text)
                actual = [
                    (f["line"], f["column"], f["rule"])
                    for f in report["findings"]
                    if f["severity"] == "error" or f["rule"] == "FMT004"
                ]
                self.assertEqual(actual, target)
                self.assertEqual(report["summary"]["checks"], size - count)
                self.assertFalse(report["summary"].get("unconfirmed_checks"))
                self.assertFalse(report["summary"]["uncertain_regions"])
                units = report["files"][0]["declarations"]
                calls = {r["name"]: r["references"] for r in units if r["name"] in links}
                self.assertEqual(calls, links)

    def test_source(self):
        self.compare(lambda text: assess({"Fees.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)


NAMES = """namespace Quantity
abbrev Amount := Nat
def fee := 3
def tax (n : Amount) : Amount := n + 1
protected def extra := 7
namespace Regional
def rate := 4
end Regional
end Quantity

namespace Other
def fee := 5
def tax (n : Nat) := n + 2
end Other

def payment : Nat := open Quantity in fee
def paid : Nat := open Quantity in tax fee
def shadowed (fee : Nat) : Nat := open scoped Quantity in fee
def localTax : Nat := open Quantity in let tax := 2; fee + tax
def named : Nat := open Quantity (fee) in fee
def renamed : Nat := open Quantity renaming fee → charge in charge
def hidden : Nat := open Quantity hiding fee in open Other in fee
def regional : Nat := open Quantity in Regional.rate
def together : Nat × Nat := (open Quantity in fee, open Other in fee)
def extra : Nat := 8
def protectedTest : Nat := open Quantity in extra
def selectedExtra : Nat := open Quantity renaming extra → surcharge in surcharge
def data : Nat := open Quantity in show Amount from fee
def label := open Quantity in `fee
def checked := open Quantity in ``fee
open Quantity in
def header (n : Amount) : Amount := n
open Quantity in
def adjacent : Nat := fee
def typed : Nat := (open Quantity in show Amount from 1)
namespace Other
def nearer : Nat := open Quantity in fee
end Other
def outward : Nat := open Quantity in open Regional in rate
def escape : Nat × Nat := (open Quantity in fee, Other.fee)
def standalone : Nat := let fee := open Quantity in fee; fee + 2
#guard payment == 3
#guard paid == 4
#guard shadowed 9 == 9
#guard localTax == 5
#guard named == 3
#guard renamed == 3
#guard hidden == 5
#guard regional == 4
#guard together == (3,5)
#guard protectedTest == 8
#guard selectedExtra == 7
#guard data == 3
#guard header 3 == 3
#guard adjacent == 3
#guard typed == 1
#guard Other.nearer == 5
#guard outward == 4
#guard escape == (3,5)
#guard standalone == 5
"""

EDGES = {
    "Quantity.tax": ["Quantity.Amount"],
    "payment": ["Quantity.fee"],
    "paid": ["Quantity.fee", "Quantity.tax"],
    "localTax": ["Quantity.fee"],
    "named": ["Quantity.fee"],
    "renamed": ["Quantity.fee"],
    "hidden": ["Other.fee"],
    "regional": ["Quantity.Regional.rate"],
    "together": ["Other.fee", "Quantity.fee"],
    "protectedTest": ["extra"],
    "selectedExtra": ["Quantity.extra"],
    "data": ["Quantity.Amount", "Quantity.fee"],
    "checked": ["Quantity.fee"],
    "header": ["Quantity.Amount"],
    "adjacent": ["Quantity.fee"],
    "typed": ["Quantity.Amount"],
    "Other.nearer": ["Other.fee"],
    "outward": ["Quantity.Regional.rate"],
    "escape": ["Other.fee", "Quantity.fee"],
    "standalone": ["Quantity.fee"],
}


class OpenNames(unittest.TestCase):
    def compare(self, report):
        self.assertEqual(report["summary"]["checks"], 19)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertFalse([f for f in report["findings"] if f["severity"] == "error"])
        units = report["files"][0]["declarations"]
        self.assertEqual(len(units), 29)
        self.assertEqual({r["name"]: r["references"] for r in units if r["references"]}, EDGES)

    def test_source(self):
        self.compare(assess({"Quantity.lean": NAMES}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate(NAMES))

    def test_unresolved_open_preserves_ambiguity(self):
        text = """namespace First
def charge := 4
end First
namespace Second
def charge := 5
end Second
def ambiguous : Nat := open First Second in charge
def charge := 6
def conflict : Nat := open First in charge
def selected : Nat := open First in First.charge
"""
        units = assess({"Ambiguous.lean": text})["files"][0]["declarations"]
        right = {r["name"]: r["references"] for r in units}
        self.assertEqual(right["ambiguous"], [])
        self.assertEqual(right["conflict"], [])
        self.assertEqual(right["selected"], ["First.charge"])

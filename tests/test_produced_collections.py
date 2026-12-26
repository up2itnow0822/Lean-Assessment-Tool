"""A returned collection supplies the function for the next call."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

HEADER = """def registerNo := 40
abbrev Charge := True → Nat → Nat
abbrev Quote := Nat → True → Nat
def sale : Charge := fun _ n => n + 4
def turn (f : Charge) : Quote := fun n h => f h n
def relay {α : Type} (v : α) : α := v
def current : List Charge := [sale]
def single : Option Charge := some sale
def period (f : Charge) : List Quote := [turn f]
def options (n : Nat := 3) : Option Charge := some sale
def orders (_ : Nat) (n : Nat) : List Charge := [sale]
def catalog {n : Nat} (i : Fin n) : Array Charge := #[sale]
def tomorrow (n : Nat) := some sale
def Nat.prices (_ : Nat) : Option Charge := some sale
abbrev Book := Vector Charge 1
abbrev Lookup := Nat → List Charge
def rates (_ : Nat) : Book := #v[sale]
def issue : Lookup := fun _ => current
"""
VALUE = "(by exact sorry)"
PROOF = "(let _orderStamp := registerNo; sorry)"


def returned():
    # All the values in this group take the proof first.
    for name in ("options", "options 3", "options (n := 3)", "tomorrow 2", "(3 : Nat).prices"):
        yield f"(({name}).map F).getD 0"
    for name in ("orders 1 2", "issue 3", "(orders 1 2).map id"):
        yield f"(({name}).map F).sum"
    yield "let get := orders 1; ((get 2).map F).sum"
    yield "let costs := orders 1 2; (costs.map F).sum"
    yield "let get : Lookup := issue; ((get 2).map F).sum"
    yield "(orders 1 2 |>.map F).sum"
    yield "(List.map F (orders 1 2)).sum"
    yield "(List.map F [relay sale]).sum"
    yield "((@catalog 1 (0 : Fin 1)).map F).foldl Nat.add 0"
    yield "((rates 3).map F).toArray.foldl Nat.add 0"


def callbacks():
    # Each yielded callback turns the arguments around unless it explicitly returns f.
    for mapper in (
        "fun f => (relay turn) f",
        "(fun g f => g f) turn",
        "fun f => let g (h : Charge) := turn h; g f",
        "fun f => (if true then turn else turn) f",
        "fun f => (turn f, f).1",
    ):
        yield f"((current.map ({mapper})).map F).sum", False
    for mapper in (
        "fun f => (turn f, f).2",
        "fun f => match some f with | some h => h | none => f",
    ):
        yield f"((current.map ({mapper})).map F).sum", True
    for mapper in (
        "some ∘ turn",
        "fun f => Option.some (val := turn f)",
        "fun f => .some (turn f)",
    ):
        yield f"((single.bind ({mapper})).map F).getD 0", False
    yield "((current.flatMap (fun f => (period f).reverse)).map F).sum", False
    yield "((List.map id (current.map turn)).map F).sum", False


def charges():
    lines: list[str] = [*HEADER.splitlines()]
    expected = []
    checks = []
    cases = [(term, True) for term in returned()] + list(callbacks())
    for i, (term, proof_first) in enumerate(cases):
        args = (PROOF, VALUE) if proof_first else (VALUE, PROOF)
        call = f"(fun cost => cost {' '.join(args)})"
        expression = term.replace(" F)", " " + call + ")").replace(" F ", " " + call + " ")
        lines.append(f"def quote{i} : Nat := {expression}")
        lines.append(f"def window{i} (i : Fin ({expression})) := i.val")
        for row in (len(lines) - 1, len(lines)):
            expected.append((row, lines[row - 1].index(VALUE) + VALUE.index("sorry") + 1))
        checks.extend((f"#guard quote{i} == 9", f"#guard window{i} ⟨3, by decide⟩ == 3"))
    draft = "\n".join(lines) + "\n"
    fixed = draft.replace(VALUE, "5").replace(PROOF, "True.intro")
    return draft, expected, fixed + "\n".join(checks) + "\n"


class ProducedCollections(unittest.TestCase):
    def verify(self, read):
        draft, expected, fixed = charges()
        self.assertEqual(len(expected), 56)
        after = read(fixed)
        self.assertEqual(locations(after), [])
        self.assertEqual(after["summary"]["checks"], len(expected))
        self.assertEqual(after["summary"]["uncertain_regions"], 0)
        pending = read(draft, after)
        self.assertEqual(locations(pending), expected)
        self.assertEqual(pending["summary"]["uncertain_regions"], 0)
        self.assertFalse(gate(pending, fail_on="error")["passed"])
        self.assertFalse(any("registerNo" in links for links in references(pending).values()))
        for kind in ("text", "html", "markdown", "sarif", "json"):
            self.assertNotIn("_orderStamp", render(pending, kind))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

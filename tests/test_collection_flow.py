"""Check a selected function at its use in a program and in a dependent type."""

import shutil
import unittest
from itertools import product

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

SELECTIONS = (
    "rates.head?.getD quote X",
    "rates.getLast?.get (by decide) X",
    "fees.back?.getD (fun _ _ => 0) X",
    "let first := rates.head?; first.getD quote X",
    "(fees.set 0 quote)[0] X",
    "fixed[0] X",
    "fixed.get ⟨0, by decide⟩ X",
    "let xs : Vector Rate 1 := #v[quote]; xs[0] X",
)
STEPS = (
    "(rates.reverse.map (fun read => read X)).sum",
    "((rates.filter (fun _ => true)).map (fun read => read X)).sum",
    "((rates.map id).map (fun read => read X)).sum",
    "(rates |> List.map (fun read => read X)).sum",
    "rates |> List.foldl (fun total read => total + read X) 0",
    "rates.foldl (fun read read => read X) 0",
    "(rates[0]?.map (fun read => read X)).getD 0",
    "(rates.map (fun read => by exact read X)).sum",
)
SAVING = (
    "let use := read; use X",
    "let use := id read; let next := use; next X",
    "let use := [read].headD read; use X",
    "let use := fun a => fun b => read a b; use X",
    "let both : Rate × Nat := (read, 9); both.1 X",
    "(fun use => use X) read",
    "id (α := Rate) read X",
)


def cases():
    yield from SELECTIONS + STEPS
    for body in SAVING:
        yield "(rates.map (fun read => " + body + ")).sum"


def prices(reverse, approval, amount):
    domain = "Nat → True → Nat" if reverse else "True → Nat → Nat"
    bind = "x _" if reverse else "_ x"
    rows = [
        f"abbrev Rate := {domain}",
        f"def quote : Rate := fun {bind} => 2 + x",
        "def referenceId : Nat := 13",
        "def rates := [quote]",
        "def fees : Array Rate := #[quote]",
        "def fixed : Vector Rate 1 := #v[quote]",
    ]
    args = f"{amount} {approval}" if reverse else f"{approval} {amount}"
    sites = []
    for call, bound in product(cases(), (False, True)):
        expression = call.replace("X", args)
        suffix = f"(i : Fin ({expression})) := i.val" if bound else f": Nat := {expression}"
        rows.append(f"def price{len(rows)} {suffix}")
        if amount == "sorry":
            position = rows[-1].index(amount) if reverse else rows[-1].rindex(amount)
            sites.append((len(rows), position + 1))
        if not bound and amount != "sorry":
            rows.append(f"#guard price{len(rows) - 1} == 7")
    return "\n".join(rows) + "\n", sites


def default_rate(fn, defaulted, reverse):
    domain, init, remaining = ("Nat", "5", "True") if reverse else ("True", "True.intro", "Nat")
    typ = f"optParam {domain} {init}" if defaulted == "optParam" else f"{domain} := {init}"
    return f"def {fn} (_a : {typ}) (_b : {remaining}) : Nat := 7"


def defaults():
    rows = ["def referenceId := 42"]
    sites = []
    proof = "(let _receiptCode := referenceId; sorry)"
    for defaulted, reverse in product(("ordinary", "optParam"), (False, True)):
        fn = "tax" + str(len(rows))
        rows.append(default_rate(fn, defaulted, reverse))
        for explicit, container, bound in product(
            (False, True), ("[f]", "#[f]", "(some f)"), (False, True)
        ):
            value = container.replace("f", ("@" if explicit else "") + fn)
            args = proof if reverse else "sorry"
            if explicit:
                args = "sorry " + proof if reverse else proof + " sorry"
            last = ".getD 0" if container.startswith("(") else ".sum"
            call = f"({value}.map (fun r => r {args})){last}"
            suffix = f"(i : Fin ({call})) := i.val" if bound else f": Nat := {call}"
            rows.append(f"def cost{len(rows)} {suffix}")
            if explicit or not reverse:
                col = rows[-1].index("sorry") if reverse else rows[-1].rindex("sorry")
                sites.append((len(rows), col + 1))
    return "\n".join(rows) + "\n", sites


class CollectionFlow(unittest.TestCase):
    def verify(self, report, expected):
        self.assertEqual(locations(report), expected)
        self.assertFalse(any("referenceId" in names for names in references(report).values()))
        for fmt in ("json", "text", "html", "sarif", "markdown"):
            self.assertNotIn("_receiptCode", render(report, fmt))

    def run_cases(self, reader):
        text, sites = defaults()
        self.assertEqual(len(sites), 36)
        self.verify(reader(text), sites)
        for reverse in (False, True):
            complete = reader(prices(reverse, "True.intro", "5")[0])
            private = "(let _receiptCode := referenceId; True.intro)"
            updated = reader(prices(reverse, private, "5")[0], baseline=complete)
            self.assertEqual(updated["summary"]["checks"], 23)
            self.assertEqual(updated["score"], complete["score"])
            self.assertEqual(references(updated), references(complete))
            self.verify(updated, [])
            unfinished = private.replace("True.intro", "sorry")
            text, sites = prices(reverse, unfinished, "sorry")
            self.assertEqual(len(sites), 46)
            observed = reader(text, baseline=updated)
            self.verify(observed, sites)
            self.assertFalse(gate(observed, fail_on="error")["passed"])

    def test_source(self):
        self.run_cases(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.run_cases(evaluate)

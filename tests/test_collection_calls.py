"""Exercise the same selected function in a value and in a computed bound."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references


def selections():
    for kind, value, field in (
        ("List", "[weigh]", "head"),
        ("List", "[weigh]", "getLast"),
        ("Array", "#[weigh]", "back"),
        ("Option", "(some weigh)", "get"),
    ):
        typed = f"({value} : ({kind} F))"
        yield f"{typed}.{field} (by decide)"
        yield f"{kind}.{field} {typed} (by decide)"
        yield f"let saved := {value}; saved.{field} (by decide)"
        yield f"(show {kind} F from {value}) |>.{field} (by decide)"
        yield f"(id {value}).{field} (by decide)"
    yield from (
        "[weigh].get ⟨0, by decide⟩",
        "List.get [weigh] ⟨0, by decide⟩",
        "let f := [weigh].get ⟨0, by decide⟩; f",
        "([weigh].head?).getD fallback",
        "#[weigh].back? |>.getD fallback",
        "(List.head? [weigh]).getD (fun _ _ => 0)",
        "id ([weigh].headD (fun _ _ => 0))",
        "weighers.getLast (by decide)",
        "List.head weighers (by decide)",
        "other.back (by decide)",
        "someWeigher.get (by decide)",
    )
    for prefix in ("", "#"):
        yield f"{prefix}[weigh][0]"
        yield f"{prefix}[weigh][0]?.getD (fun _ _ => 0)"
        yield f"({prefix}[weigh][0]?).getD fallback"
        yield f"{prefix}[weigh][0]? |>.getD (fun _ _ => 0)"
        yield f"{prefix}[weigh].getD 0 (fun _ _ => 0)"


def ordered(reverse=False, *, repair=False):
    domain = "(Nat → True → Nat)" if reverse else "(True → Nat → Nat)"
    signature = "(n : Nat) (_ok : True)" if reverse else "(_ok : True) (n : Nat)"
    lines = [
        "def auditNumber : Nat := 81",
        f"def weigh {signature} : Nat := n + 3",
        f"def fallback {signature} : Nat := n + 5",
        "def weighers := [weigh]",
        f"def other : Array {domain} := #[weigh]",
        f"def someWeigher := (some weigh : Option {domain})",
    ]
    expected = []
    approval = "(let _reviewId := auditNumber; sorry)"
    amount = "5" if repair else "sorry"
    args = f"{amount} {approval}" if reverse else f"{approval} {amount}"
    for callee, bound in product(selections(), (False, True)):
        call = callee.replace(" F", " " + domain) + " " + args
        suffix = f"(i : Fin ({call})) : Nat := i.val" if bound else f": Nat := {call}"
        lines.append(f"def shipment{len(lines)} {suffix}")
        if not repair:
            column = lines[-1].index(amount) if reverse else lines[-1].rindex(amount)
            expected.append((len(lines), column + 1))
    return "\n".join(lines) + "\n", expected


def named():
    """The selected collection determines the labels, even in a prefix call."""
    lines = [
        "def auditNumber : Nat := 9",
        "def weigh (_ok : True) (n : Nat) := n + 10",
        "def fallback (_valid : True) (amount : Nat) := amount + 20",
    ]
    expected = []
    for call, proof_first in product(
        (
            "List.getD [weigh] 0 fallback",
            "List.headD [weigh] fallback",
            "[weigh].getLastD fallback",
            "Array.getD #[weigh] 0 fallback",
            "(some weigh).getD fallback",
            "let f := [weigh].headD fallback; f",
        ),
        (True, False),
    ):
        proof = "(let _reviewId := auditNumber; True.intro)"
        args = f"(_ok := {proof}) sorry" if proof_first else f"(n := sorry) {proof}"
        lines.append(f"def inspect{len(lines)} (k : Fin ({call} {args})) := k.val")
        expected.append((len(lines), lines[-1].index("sorry") + 1))
    lines.append("def shipped := [weigh].headD fallback (n := 4) True.intro")
    lines.append("#guard shipped == 14")
    return "\n".join(lines) + "\n", expected


def source(text, baseline=None):
    return assess({"Readings.lean": text}, baseline=baseline)


class CollectionCalls(unittest.TestCase):
    def check_report(self, report, expected):
        self.assertEqual(locations(report), expected)
        self.assertFalse(any("auditNumber" in row for row in references(report).values()))
        for fmt in ("json", "markdown", "sarif", "html", "text"):
            self.assertNotIn("_reviewId", render(report, fmt))

    def run_reader(self, reader):
        text, sites = named()
        report = reader(text)
        self.check_report(report, sites)
        self.assertEqual(report["summary"]["checks"], 1)
        for reverse in (False, True):
            text, sites = ordered(reverse)
            self.assertEqual(len(sites), 82)
            report = reader(text)
            self.check_report(report, sites)
            self.assertFalse(gate(report, fail_on="error")["passed"])
            fixed = reader(ordered(reverse, repair=True)[0], baseline=report)
            self.check_report(fixed, [])
            self.assertTrue(gate(fixed, fail_on="error")["passed"])
            self.assertEqual(references(fixed), references(report))
            resolved = fixed["comparison"]["resolved_findings"]
            self.assertEqual(sum(t["rule"] == "COR001" for t in resolved), len(sites))

    def test_source(self):
        self.run_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.run_reader(evaluate)

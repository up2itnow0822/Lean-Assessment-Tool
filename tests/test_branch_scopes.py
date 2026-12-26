"""Renaming a branch variable must not trade a program hole for a proof."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references
from .unpacked_cases import UNPACKED

# The branch variable can have the same spelling as the other parameter.
# The program computes a reduced price, and the approval may contain a note.
BOTH = [
    "match X with | Y => Y",
    "match PLift.up X with | ⟨Y⟩ => Y",
    "match PLift.up X with | .up Y => Y",
    "match PProd.mk X n with | ⟨Y, _⟩ => Y",
    "match PProd.mk n X with | PProd.mk _ Y => Y",
    "match PProd.mk n (PLift.up X) with | ⟨_, ⟨Y⟩⟩ => Y",
    "match X, n with | Y, _ => Y",
    "match id X with | Y => id Y",
    "match h : X with | Y => Y",
    "let item := PLift.up X; match item with | ⟨Y⟩ => Y",
    "let Y := Z; match X with | Y => Y",
    "match X with | Y => let a := Y; a",
    "match X with | Y => match Y with | a => a",
    "match PLift.up X with | ⟨Y⟩ => (by exact Y)",
]
PROOFS = [
    "if n : True then n else (by contradiction)",
    "match n : () with | () => n",
    "match lifted with | ⟨n⟩ => n",
    "match nested with | ⟨_, ⟨n⟩⟩ => n",
]
PRICES = [
    "match (n, 3) with | (paid, _) => paid",
    "match some n with | some paid => paid | none => n",
    "match some n with | .some paid => paid | .none => n",
    "if let some paid := some n then paid else n",
    "match nested with | ⟨paid, _⟩ => paid",
]
NOTE = "(by let _approvalNote := verifyCode; exact sorry)"
HOLE = "(by exact sorry)"
HEAD = """set_option linter.unusedVariables false
def verifyCode := 87
def offer {α : Sort u} (stamp : Nat) (item : α) : α := item
"""
PARAMS = (
    "(n : Nat) (paid : True) (amount : Nat) (lifted : PLift True) (nested : PProd Nat (PLift True))"
)


def operand(form, proof):
    selected, other, typ = ("paid", "n", "True") if proof else ("n", "paid", "Nat")
    return form.replace("X", selected).replace("Y", other).replace("Z", other).replace("R", typ)


def orders(fixed=False, patterns=None):
    lines: list[str] = [*HEAD.rstrip().splitlines()]
    sites = []
    links = {}
    for role, expressions in patterns or [(True, BOTH + PROOFS), (False, BOTH + PRICES)]:
        for form, wrap in product(expressions, [False, True]):
            term = operand(form, role)
            test = NOTE if role else "n" if fixed else HOLE
            claim = (
                f"PLift.up (offer verifyCode {test}) = PLift.up ({term})"
                if wrap
                else f"{test} = ({term})"
            )
            key = f"order{len(links)}"
            lines.append(f"def {key} {PARAMS}")
            lines.append(f"    (_ok : {claim}) : Nat := n - 1")
            if not role and not fixed:
                sites.append((len(lines), lines[-1].index("sorry") + 1))
            else:
                lines.append(
                    f"#guard {key} 13 True.intro 5 ⟨True.intro⟩ ⟨13, ⟨True.intro⟩⟩ rfl == 12"
                )
            links[key] = ["offer", "verifyCode"] if wrap and not role else []
    return "\n".join(lines) + "\n", sites, links


def source(text, baseline=None):
    return assess({"Offers.lean": text}, baseline=baseline)


class BranchScopes(unittest.TestCase):
    def compare(self, reader, patterns=None):
        initial = None
        for fixed in (False, True):
            text, sites, links = orders(fixed, patterns)
            report = reader(text, initial)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(report["summary"]["checks"], len(links) - len(sites))
            self.assertFalse(report["summary"].get("unconfirmed_checks"))
            self.assertEqual(locations(report), sites)
            self.assertEqual(gate(report, fail_on="error")["passed"], fixed)
            actual = references(report)
            for key, expected in links.items():
                self.assertCountEqual(actual[key], expected, key)
            for kind in ("text", "json", "html", "sarif", "markdown"):
                self.assertNotIn("_approvalNote", render(report, kind))
            if initial:
                # Restoring n also changes the width of the declaration. Check the
                # identities of all repaired values separately from line lengths.
                repaired = {
                    item["fingerprint"]
                    for item in report["comparison"]["resolved_findings"]
                    if item["rule"] == "COR001"
                }
                expected = {
                    item["fingerprint"] for item in initial["findings"] if item["rule"] == "COR001"
                }
                self.assertEqual(repaired, expected)
                self.assertEqual(len(repaired), len(orders(False, patterns)[1]))
            initial = report

    def test_source(self):
        self.compare(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.compare(evaluate)

    def test_unpacked_source(self):
        self.compare(source, UNPACKED)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_unpacked_lean(self):
        self.compare(evaluate, UNPACKED)

    def test_domain_branches(self):
        text = (
            HEAD
            + f"""def tag := 17
def quote (n : Nat) (paid : True)
    (_ok : match paid with | n => {NOTE} = n) := n
def payment (n : Nat) (paid : True)
    (_ok : match n with | paid => {HOLE} = paid) := n
def copy (n : Nat) (paid : True)
    (_ok : if n : True then {NOTE} = n else True) := n
def fallbackTag (n : Nat)
    (_ok : (match some n with | some tag => tag | none => tag) = n) := n
def privateTag (n : Nat) (_ok : (match n with | tag => tag) = n) := n
def verify (n : Nat) (paid : True)
    (_ok : let ⟨n⟩ := PLift.up paid; {NOTE} = n) := n
def localTag (n : Nat) (_ok : (let ⟨tag⟩ := PLift.up n; tag) = n) := n
def localFun (n : Nat) (_ok : ((fun ⟨tag⟩ => tag) (PLift.up n)) = n) := n
def outerTag (n : Nat) (_ok : (let ⟨tag⟩ := PLift.up tag; tag) = n) := n
"""
        )
        row = next((i, line) for i, line in enumerate(text.splitlines(), 1) if HOLE in line)
        for reader in [source, evaluate] if shutil.which("lean") else [source]:
            report = reader(text)
            self.assertEqual(locations(report), [(row[0], row[1].index("sorry") + 1)])
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertFalse(
                [
                    f
                    for f in report["findings"]
                    if f["severity"] == "error" and f["rule"] != "COR001"
                ]
            )
            for name in ("privateTag", "localTag", "localFun"):
                self.assertEqual(references(report)[name], [], name)
            self.assertEqual(references(report)["outerTag"], ["tag"])
            self.assertEqual(references(report)["fallbackTag"], ["tag"])
            self.assertNotIn("_approvalNote", render(report, "json"))

    def test_binder_renaming(self):
        original = """def discounted (n : Nat) (valid : 0 < n)
    (_ok : (by let _comment := 24; exact sorry) = (match valid with | n => n)) := n - 1
#guard discounted 13 (by decide) rfl == 12
"""
        a = source(original)
        b = source(original.replace("| n => n", "| note => note"), a)
        self.assertEqual(locations(a), [])
        self.assertEqual(a["score"], b["score"])
        self.assertNotIn("_comment", render(a, "html"))
        self.assertEqual(b["comparison"]["resolved"], 0)

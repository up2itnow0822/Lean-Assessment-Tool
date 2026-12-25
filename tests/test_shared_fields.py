"""An amount and a proof of payment may be adjacent fields of one expression."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate

from .test_assertions import evaluate
from .test_signature_order import locations, references

PRELUDE = """set_option linter.unusedVariables false
def stamp := 17
def relay {α : Sort u} (code : Nat) (value : α) : α := value
def price (x : Nat) := x + 1
def registered := 6
def confirmed : True := True.intro
"""
# Each ?fee is program data even if the proof supplies another hole on the same line.
PAIRS = [
    "(⟨?proof, id ?fee⟩ : PProd True Nat) = PProd.mk paid amount",
    "(⟨?proof, id ?fee⟩ : PProd True Nat) = ⟨paid, amount⟩",
    "PProd.mk ?proof (id ?fee) = ⟨paid, amount⟩",
    "⟨?proof, id ?fee⟩ = PProd.mk paid amount",
    "(⟨?proof⟩ : PLift True) = PLift.up paid",
    "PLift.up ?proof = ⟨paid⟩",
    "PProd.mk ?proof (id ?fee) = PProd.mk confirmed (price amount)",
    "PLift.up ?proof = PLift.up (match true with | true => paid | _ => paid)",
    "PProd.mk ?proof (id ?fee) = ((fun (x) => x) (PProd.mk paid amount))",
    "PProd.mk ?proof (id ?fee) = (let t := PProd.mk paid amount; id t)",
    "PProd.mk ?proof (id ?fee) = (let ok := paid; PProd.mk ok amount)",
    "PProd.mk ?proof (id ?fee) = PProd.mk paid (if True then 7 else amount)",
    "PProd.mk (id ?fee) ?proof = PProd.mk registered confirmed",
    "PProd.mk (show Nat by exact ?fee) ?proof = PProd.mk amount paid",
    "PProd.mk (show _ by exact ?fee) ?proof = PProd.mk amount paid",
    "PProd.mk ((?fee : Nat) : Nat) ?proof = PProd.mk amount paid",
    "PProd.mk ((fun (x : _) => x) ?fee) ?proof = PProd.mk amount paid",
    "PProd.mk ((fun x => x) ?proof) ?fee = PProd.mk paid amount",
    "PProd.mk (match true with | true => amount | _ => ?fee) ?proof = PProd.mk amount paid",
    "PProd.mk (match true with | true => ?proof | _ => paid) ?fee = PProd.mk paid amount",
    "(PProd.mk (id ?fee) ?proof : PProd Nat True) = PProd.mk registered paid",
    "PProd.mk (id ?fee) ?proof = (PProd.mk amount paid |> id)",
    "let price := paid; PProd.mk ?proof (id ?fee) = PProd.mk price amount",
    "let confirmed := amount; PProd.mk ?proof (id ?fee) = PProd.mk paid confirmed",
]
VALUES = [
    "(?fee, amount) = (amount, amount)",
    "((fun (x : Nat) => x) ?fee) = amount",
    "(match true with | true => ?fee | _ => amount) = amount",
    "(match true with | true => amount | _ => ?fee) = amount",
    "PLift.up ((fun x => x) ?fee) = PLift.up amount",
    "((?fee, amount) : Nat × Nat) = (amount, amount)",
    "(amount, ?fee, amount) = (amount, amount, amount)",
    "Prod.mk ?fee amount = Prod.mk registered amount",
    "[?fee] = [amount]",
    "List.cons ?fee [] = List.cons amount []",
    "#[price ?fee] = #[price amount]",
    "some (Prod.mk ?fee amount) = some (Prod.mk amount amount)",
    "some ?fee = some registered",
    "?fee + 1 = amount + 1",
    "price (?fee + 1) = price (amount + 1)",
    "price (if True then ?fee else amount) = price amount",
    "price (let n := ?fee; n) = price amount",
    "(let n : Nat := ?fee; price n) = price amount",
    "(let n := amount; ?fee = n)",
    "let n := ?fee; price n = price amount",
    "?fee = registered",
    "amount = (?fee : _)",
    "HEq (PProd.mk (?fee : Nat) amount) (PProd.mk paid amount)",
]


def shipments(proof):
    lines: list[str] = [*PRELUDE.splitlines()]
    sites = []
    links = {}
    for i, (claim, missing) in enumerate(product(PAIRS + VALUES, ["sorry", "(by exact sorry)"])):
        name = f"entry{i}"
        equation = claim.replace("?proof", proof)
        line = f"def {name} (paid : True) (amount : Nat) (_ok : {equation}) := amount"
        if "?fee" in line:
            sites.append((len(lines) + 1, line.index("?fee") + missing.index("sorry") + 1))
        links[name] = [
            key for key in ("price", "registered") if key in claim and f"let {key}" not in claim
        ]
        lines.append(line.replace("?fee", missing))
    return "\n".join(lines) + "\n", sites, links


# In each comparison the *opposite* side tells us what kind of value
# the two missing inputs of the relay call must produce.
RESULTS = [
    "(({v} : {t}))",
    "(show _ from {v})",
    "((fun (x : _) => x) {v})",
    "(match true with | _ => {v})",
    "(let item : {t} := {v}; item)",
    "(let f := @id; f {v})",
    "(let f := @relay; f stamp {v})",
    "(let f := @relay; f stamp ({v} : {t}))",
    "(let f := @relay; let g := @f; g stamp {v})",
    "({v} |> relay stamp)",
    "(by exact id {v})",
    "(by let a := {v}; exact a)",
]


def lifted():
    lines: list[str] = [*PRELUDE.splitlines()]
    sites = []
    links = {}
    for i, (form, (value, typ)) in enumerate(
        product(
            RESULTS,
            [("paid", "True"), ("confirmed", "True"), ("amount", "Nat"), ("registered", "Nat")],
        )
    ):
        item = form.format(v=value, t=typ)
        name = f"shipment{i}"
        source = "(relay (by exact sorry) (by exact sorry))"
        claim = f"PLift.up {source} = PLift.up {item}"
        lines.append(f"def {name} (paid : True) (amount : Nat) (_ok : {claim}) := amount")
        links[name] = []
        if typ == "Nat":
            sites.extend(
                (len(lines), col + 1)
                for col in (lines[-1].index("sorry"), lines[-1].rindex("sorry"))
            )
            links[name] = [target for target in ("registered", "stamp", "relay") if target in claim]
    return "\n".join(lines) + "\n", sites, links


class SharedFields(unittest.TestCase):
    def inspect(self, reader):
        self.compare(
            reader, shipments("(relay stamp (by let _approvalNote := stamp; exact sorry))")
        )
        self.compare(reader, lifted())

    def compare(self, reader, sample):
        text, sites, links = sample
        report = reader(text)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(locations(report), sites)
        errors = [f["rule"] for f in report["findings"] if f["severity"] == "error"]
        self.assertEqual(errors, ["COR001"] * len(sites))
        actual = references(report)
        for name, targets in links.items():
            self.assertCountEqual(actual[name], targets, name)
        for kind in ("text", "json", "markdown", "html", "sarif"):
            self.assertNotIn("_approvalNote", render(report, kind))

    def test_source(self):
        self.inspect(lambda text: assess({"Entries.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate)

    def test_proof_only_changes(self):
        original, _, _ = shipments("(relay stamp (by let _innerCode := stamp; exact sorry))")
        previous = assess({"Stamp.lean": original})
        revision = {"Stamp.lean": original.replace("_innerCode", "_otherCode")}
        self.assertEqual(previous["findings"], assess(revision)["findings"])
        changed = assess(revision, baseline=previous)
        self.assertEqual(previous["score"], changed["score"])
        self.assertEqual(changed["comparison"]["new"], 0)
        self.assertEqual(changed["comparison"]["resolved"], 0)
        self.assertFalse(gate(previous, fail_on="error")["passed"])
        self.assertTrue(gate(changed, fail_on="error")["passed"])

"""A data constructor may enclose a proof, another program, or both."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render

from .test_assertions import evaluate
from .test_signature_order import locations, references

PRELUDE = """set_option linter.unusedVariables false
def stampNumber := 8
def relay {α : Sort u} (stamp : Nat) (value : α) : α := value
def bill (fee : Nat) : Nat := fee + 8
"""
WRAPPERS = [
    "PLift.up {x}",
    "PLift.up (down := {x})",
    "@PLift.up {t} {x}",
    "some (PLift.up {x})",
    "Option.some (PLift.up {x})",
    "Option.some (val := PLift.up {x})",
    "Prod.mk 5 (PLift.up {x})",
    "id (PLift.up {x})",
    "PLift.up (id {x})",
]
PENDING = [
    "some (bill (by exact sorry)) = some 14",
    "some 14 = Option.some (val := bill sorry)",
    "some 14 = @Option.some Nat (by exact sorry)",
    "PLift.up item = @PLift.up Nat (by exact sorry)",
    "id (by exact sorry) = item",
    "item = id sorry",
    "Eq item (id (a := sorry))",
    "id sorry = (item : Nat)",
    "id (by exact sorry) = 14",
    "let fee := bill (by exact sorry); fee = item",
    "(by exact sorry : Nat) = item",
]


# The number identifies the unfinished data operand, counting from one.
# Zero means every placeholder is proof-only.
SHARED = [
    ("PLift.up (relay stampNumber (by exact sorry)) = PLift.up paid", 0, []),
    (
        "PLift.up (relay stampNumber (by exact sorry)) = PLift.up amount",
        1,
        ["relay", "stampNumber"],
    ),
    ("some (by exact sorry) = some amount", 1, []),
    ("some sorry = Option.some amount", 1, []),
    ("some (id sorry) = some amount", 1, []),
    ("PLift.up (relay stampNumber (by exact sorry)) = @PLift.up True paid", 0, []),
    ("PLift.up (relay stampNumber (by exact sorry)) = PLift.up (relay 4 paid)", 0, []),
    (
        "PLift.up (relay stampNumber (by exact sorry)) = PLift.up (relay 4 amount)",
        1,
        ["relay", "stampNumber"],
    ),
    ("PProd.mk (relay stampNumber (by exact sorry)) (id sorry) = PProd.mk paid amount", 2, []),
    ("PLift.up (relay stampNumber (by exact sorry)) = (⟨paid⟩ : PLift True)", 0, []),
    ("PProd.mk (id sorry) (relay stampNumber (by exact sorry)) = PProd.mk amount paid", 1, []),
    ("PProd.mk (snd := relay stampNumber sorry) (fst := id sorry) = PProd.mk amount paid", 2, []),
    ("Option.some (PLift.up (relay stampNumber sorry)) = some (PLift.up paid)", 0, []),
    (
        "HEq (PProd.mk (relay stampNumber (sorry : Nat)) amount) (PProd.mk paid amount)",
        1,
        ["relay", "stampNumber"],
    ),
    (
        "(PProd.mk paid amount) ≍ PProd.mk (relay stampNumber (sorry : Nat)) amount",
        1,
        ["relay", "stampNumber"],
    ),
    ("(some (by exact sorry) : Option Nat) = some 14", 1, []),
    ("PLift.up paid ≠ PLift.up (relay stampNumber (by exact sorry))", 0, []),
    ("PLift.up (relay stampNumber (by exact sorry)) = PLift.up (paid : True)", 0, []),
    ("some (by exact sorry) = some (amount : Nat)", 1, []),
    ("id (by exact sorry) = 15", 1, []),
]


def containers():
    lines: list[str] = [*PRELUDE.splitlines()]
    links = {}
    holes = []
    for i, (wrap, typ, pending) in enumerate(product(WRAPPERS, ["True", "Nat"], [True, False])):
        stamp = "stampNumber"
        if pending:
            stamp = (
                "(by exact sorry)"
                if typ == "Nat"
                else "(by let _privateCode := stampNumber; exact sorry)"
            )
        name = f"package{i}"
        lhs = wrap.format(t=typ, x=f"(relay {stamp} (item : {typ}))")
        rhs = wrap.format(t=typ, x="item")
        lines.append(f"def {name} (item : {typ}) (_ok : {lhs} = {rhs}) : Nat := 4")
        links[name] = []
        if typ == "Nat":
            links[name].append("relay")
            if pending:
                holes.append((len(lines), lines[-1].index("sorry") + 1))
            else:
                links[name].append("stampNumber")
        value = "True.intro" if typ == "True" else "12"
        lines.append(f"#guard {name} {value} rfl == 4")
    for i, claim in enumerate(PENDING):
        lines.append(f"def due{i} (item : Nat) (_ok : {claim}) := item")
        holes.append((len(lines), lines[-1].index("sorry") + 1))
        links[f"due{i}"] = ["bill"] if "bill" in claim else []
    for i, (claim, missing, targets) in enumerate(SHARED):
        name = f"settle{i}"
        line = f"def {name} (paid : True) (amount : Nat) (_ok : {claim}) := amount"
        lines.append(line)
        if missing:
            col = line.index("sorry") if missing == 1 else line.rindex("sorry")
            holes.append((len(lines), col + 1))
        links[name] = targets
    return "\n".join(lines) + "\n", holes, links


class SignatureContainers(unittest.TestCase):
    def inspect(self, reader):
        code, holes, links = containers()
        report = reader(code)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(report["summary"]["checks"], 4 * len(WRAPPERS))
        self.assertEqual(locations(report), holes)
        errors = [f["rule"] for f in report["findings"] if f["severity"] == "error"]
        self.assertEqual(errors, ["COR001"] * len(holes))
        actual = references(report)
        for name, targets in links.items():
            self.assertCountEqual(actual[name], targets, name)
        for kind in ("text", "json", "markdown", "html", "sarif"):
            self.assertNotIn("_privateCode", render(report, kind))

    def test_source(self):
        self.inspect(lambda text: assess({"Shipment.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.inspect(evaluate)

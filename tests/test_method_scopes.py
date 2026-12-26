"""Use the type of the receiver in the expression and the sort of its final call."""

import shutil
import unittest

from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

METHODS = """def List.width (xs : List Nat) : Nat := xs.length + 4
def Array.width (xs : Array Nat) : Nat := xs.size + 8
def width : Nat := 7
def fixed : List Nat := [9]
"""


def nested():
    lines: list[str] = [*METHODS.splitlines()]
    expected = {"List.width": [], "Array.width": [], "width": [], "fixed": []}
    terms = (
        "let items : List Nat := [9]; (items).width",
        "let other : List Nat := [9]; (other).width",
        "let items : List Nat := [9]; items.width",
        "let items := [9]; (items).width",
        "let other := [9]; other.width",
        "(fun (items : List Nat) => (items).width) [9]",
        "match some [9] with | some items => (items).width | none => 0",
        "(fixed).width",
        "fixed.width",
        "[9].width",
        "([9] : List Nat).width",
        "(items).width",
        "items.width",
    )
    for i, term in enumerate(terms):
        for bound in (False, True):
            name = f"size{i}{int(bound)}"
            if bound:
                body = f"(x : Fin ({term})) := items.size + x.val"
                check = f"#guard {name} #[] ⟨3, by decide⟩ == 3"
            else:
                body = f": Nat := {term}"
                check = f"#guard {name} #[] == {8 if i >= 11 else 5}"
            lines.append(f"def {name} (items : Array Nat) {body}")
            lines.append(check)
            links = ["Array.width" if i >= 11 else "List.width"]
            if "fixed" in term:
                links.append("fixed")
            expected[name] = links
    return "\n".join(lines) + "\n", expected


def pipelines():
    lines = [
        "def List.full (xs : List Nat) := xs.length == 1",
        "def Array.full (xs : Array Nat) := xs.size == 1",
        "def List.width (xs : List Nat) := xs.length + 4",
        "def Layout (ok : Bool) : Type := if ok then Nat else Nat",
        "def HasRoom (n : Nat) : Prop := n > 0",
        "def note : Nat := 5",
    ]
    values = []
    private = []
    for i, receiver in enumerate(("[5]", "#[5]", "([5])", "([5] : List Nat)", "(xs)", "xs")):
        for pipe in (".", " |>."):
            call = f"{receiver}{pipe}full"
            name = f"item{i}{int(pipe == '.')}"
            lines.append(f"def {name} (xs : List Nat) : ({call} |> Layout) := sorry")
            values.append((len(lines), lines[-1].index("sorry") + 1))
        if i == 1:
            continue
        for method in ("width", "length"):
            name = f"valid{i}{method}"
            lines.append(
                f"def {name} (xs : List Nat) : ({receiver}.{method} |> HasRoom) := (let _memo := note; sorry)"
            )
            private.append(name)
    lines.extend(["def receipt : ([5].full |> Layout) := (31 : Nat)", "#guard Nat.beq receipt 31"])
    return "\n".join(lines) + "\n", values, private


WRAPPERS = (
    METHODS
    + """def convert (xs : List Nat) : Array Nat := xs.toArray
def preserve {m : Type → Type} {α : Type} (xs : m α) : m α := xs
def same : Nat := preserve ([9] : List Nat) |>.width
def changed : Nat := convert ([9] : List Nat) |>.width
def plain (xs : List Nat) : Nat := convert xs |>.width
def wrap (xs : List Nat) : Nat := xs |>.width
#guard same == 5
#guard changed == 9
#guard plain [9] == 9
#guard wrap [9] == 5
"""
)


class MethodScopes(unittest.TestCase):
    def check_reader(self, reader):
        with self.subTest(scope="shadow"):
            text, links = nested()
            report = reader(text)
            self.assertEqual(locations(report), [])
            self.assertEqual(report["summary"]["checks"], 26)
            self.assertEqual(references(report), links)
        with self.subTest(scope="returns"):
            report = reader(WRAPPERS)
            self.assertEqual(locations(report), [])
            self.assertEqual(report["summary"]["checks"], 4)
            refs = references(report)
            self.assertEqual(refs["same"], ["List.width", "preserve"])
            self.assertEqual(refs["wrap"], ["List.width"])
            for name in ("changed", "plain"):
                self.assertEqual(refs[name], ["Array.width", "convert"])
        with self.subTest(scope="pipe"):
            text, sites, proofs = pipelines()
            report = reader(text)
            self.assertEqual(locations(report), sites)
            self.assertEqual(report["summary"]["proofs_excluded"], len(proofs))
            self.assertEqual(report["summary"]["checks"], 1)
            self.assertTrue(set(proofs).isdisjoint(references(report)))
            for fmt in ("json", "markdown", "html", "text", "sarif"):
                self.assertNotIn("_memo", render(report, fmt))

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate)

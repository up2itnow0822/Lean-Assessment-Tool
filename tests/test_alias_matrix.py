"""Keep the source gate and Lean aligned as names, binders and operand syntax vary."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

NAMES = ("True", "False", "Nat", "Ticket", "Credit", "«True»", "Value")


def operand(name, row, proof):
    forms = [
        f"(show {name} from sorry)",
        f"(show {name} by exact sorry)",
        f"(sorry : {name})",
        f"(by exact sorry : {name})",
        f"((show ({name}) from sorry))",
        f"(let v : {name} := sorry; v)",
        f"(let v := show {name} from sorry; v)",
        f"(let v := (sorry : {name}); v)",
    ]
    body = forms[row]
    return f"(let _proof := {body}; 21)" if proof else body


def bind(name, col, body, proof):
    target = "_root_.True" if proof else "_root_.Nat"
    sort = "Prop" if proof else "Type"
    return [
        f"let {name} := {target}; {body}",
        f"let {name} : {sort} := {target}; {body}",
        f"let T := {target}; let {name} := (T); {body}",
        f"(fun ({name} : {sort}) => {body}) {target}",
        f"let {name} := ({target}); (let {name} := {name}; {body})",
        f"let {name} := {target}; let _z := (let {name} := Bool; (true : {name})); {body}",
        f"let {name} := {target}\n  {body}",
    ][col]


def matrix(n, name):
    """A data hole must be found exactly. Proof edits must leave no error."""
    lines = ["def Ticket : Prop := True", "abbrev Credit := Nat"]
    expected = []
    for i in range(7):
        for j in range(8):
            for proof in (False, True):
                key = f"value{n}_{i}_{j}_{int(proof)}"
                body = bind(name, i, operand(name, j, proof), proof)
                block = f"def {key} : _root_.Nat :=\n  {body}"
                for line in block.splitlines():
                    lines.append(line)
                    if "sorry" in line and not proof:
                        expected.append((key, "COR001", len(lines), line.index("sorry") + 1))
                if proof:
                    lines.append(f"#guard {key} == 21")
    return "\n".join(lines) + "\n", expected


class AliasMatrix(unittest.TestCase):
    def check(self, read):
        for i, name in enumerate(NAMES):
            with self.subTest(name=name):
                text, expected = matrix(i, name)
                self.assertEqual(len(expected), 56)
                self.assertEqual(text.count("#guard"), 56)
                report = read(text)
                self.assertFalse(report["summary"].get("unconfirmed_checks"))
                self.assertEqual(
                    [
                        (d["declaration"], d["rule"], d["line"], d["column"])
                        for d in report["findings"]
                        if d["severity"] == "error"
                    ],
                    expected,
                )

    def test_alias_matrix(self):
        self.check(lambda text: assess({"Matrix.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_alias_matrix_against_lean(self):
        self.check(evaluate)

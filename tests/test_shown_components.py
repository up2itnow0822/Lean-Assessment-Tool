"""A comma can end a shown term without ending the surrounding program."""

import itertools
import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

SHAPES = (
    ("Nat × Nat", "(VALUE, 4)"),
    ("Nat × Nat", "(4, VALUE)"),
    ("Nat × Nat × Nat", "(VALUE, 3, 4)"),
    ("Nat × Nat × Nat", "(3, VALUE, 4)"),
    ("Nat × Nat × Nat", "(3, 4, VALUE)"),
    ("Nat × Nat", "⟨VALUE, 4⟩"),
    ("List Nat", "[VALUE, 4]"),
    ("List Nat", "[4, VALUE]"),
    ("Array Nat", "#[VALUE, 4]"),
    ("Nat × Nat", "if b then (VALUE, 4) else (1, 2)"),
    ("Nat × Nat", "match b with | true => (VALUE, 4) | _ => (2, 3)"),
    ("Nat × Nat", "let tmp := (VALUE, 4); tmp"),
    ("(Nat × Nat) × Nat", "((VALUE, 4), 5)"),
    ("List (Nat × Nat)", "[(VALUE, 4), (3, 2)]"),
    ("Nat", "VALUE"),
    ("Nat", "VALUE\nwhere\n  helper := 1"),
    ("Nat", "VALUE where helper := 1"),
    ("Id Nat", "do\n    let subtotal := VALUE\n    return subtotal"),
)
TERMS = (
    ("show Nat from (have size := sorry; size)", True),
    ("show Nat from have size := sorry; size", True),
    ("show Nat from (have size : Nat := sorry; size)", True),
    ("show Nat from (have size : True := sorry; 3)", False),
    ("show Nat from sorry", True),
    ("show Nat from (have size := 3; size)", False),
)


def components():
    lines = ["def size : Nat := 4"]
    expected = []
    for i, j, parens in itertools.product(range(len(SHAPES)), range(len(TERMS)), range(2)):
        typ, shape = SHAPES[i]
        term, unfinished = TERMS[j]
        value = f"({term})" if parens else term
        lines.append(f"def pair{i}_{j}_{parens} (b : Bool) : {typ} :=")
        start = len(lines)
        lines.extend(("  " + shape.replace("VALUE", value)).splitlines())
        if unfinished:
            index = next(k for k in range(start, len(lines)) if "sorry" in lines[k])
            expected.append((index + 1, lines[index].index("sorry") + 1, "COR001"))
    return "\n".join(lines) + "\n", expected


class Components(unittest.TestCase):
    def compare(self, reader):
        text, expected = components()
        result = reader(text)
        actual = [
            (d["line"], d["column"], d["rule"])
            for d in result["findings"]
            if d["severity"] == "error"
        ]
        self.assertEqual(actual, expected)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        uses = [d["name"] for d in result["files"][0]["declarations"] if d["references"]]
        self.assertEqual(uses, [])

    def test_source(self):
        self.compare(lambda text: assess({"Samples.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)


PROOFS = (
    "show True from trivial",
    "show True by trivial",
    "show True by { exact sorry }",
    "show True from (sorry : True)",
    "show True from have t := True.intro; t",
    "show True from if b then trivial else trivial",
    "show True from match b with | false => trivial | true => trivial",
    "show ∀ n : Nat, n = n from fun _ => rfl",
    "show ∃ n : Nat, n = 0 from ⟨0, rfl⟩",
    "show True by\n    exact sorry",
    "show True from\n    (sorry : True)",
    "show True from by\n    exact sorry",
)
TAILS = (
    "(sorry : Nat)",
    "baseFee",
    "let tmp := (sorry : Nat)\n  tmp",
    "let tmp := baseFee\n  tmp",
)


def charges():
    """An inline binding can start farther right than the next statement."""
    lines = ["def baseFee : Nat := 6"]
    expected = {"baseFee": []}
    errors = []
    for i, j, k, typed in itertools.product(
        range(len(PROOFS)), range(len(TAILS)), range(2), range(2)
    ):
        name = f"charge{i}_{j}_{k}_{typed}"
        domain = "∀ n : Nat, n = n" if i == 7 else "∃ n : Nat, n = 0" if i == 8 else "True"
        annotation = f" : {domain}" if typed else ""
        lead = " " if k == 0 else "\n  "
        proof = PROOFS[i]
        if k == 0:
            # Tactics must start to the right of the inline binder.
            proof = proof.replace("\n    exact", "\n" + " " * 44 + "exact")
        lines.extend(
            f"def {name} (b : Bool) : Nat :={lead}let _h{annotation} := {proof}".splitlines()
        )
        lines.extend(("  " + TAILS[j]).splitlines())
        expected[name] = ["baseFee"] if j % 2 else []
        if j % 2:
            lines.append(f"#guard {name} false == 6")
        else:
            pos = len(lines) - int(j == 2)
            errors.append((pos, lines[pos - 1].index("sorry") + 1, "COR001"))
    return "\n".join(lines) + "\n", expected, errors


def amounts():
    lines = ["def size : Nat := 9"]
    expected = {"size": []}
    errors = []
    for i, lead, keyword in itertools.product(range(len(TERMS)), (" ", "\n  "), ("let", "have")):
        term, hole = TERMS[i]
        name = f"amount{len(expected)}"
        expected[name] = []
        lines.extend(f"def {name} : Nat :={lead}{keyword} total := {term}".splitlines())
        if hole:
            errors.append((len(lines), lines[-1].index("sorry") + 1, "COR001"))
        lines.append("  total")
        if not hole:
            lines.append(f"#guard {name} == 3")
    return "\n".join(lines) + "\n", expected, errors


def quantified():
    """No alias in the shown proof may affect a later program or proof."""
    lines = []
    expected = {}
    errors = []
    proofs = (
        ("∀ n : Nat, n = n", "fun _ => rfl"),
        ("∃ n : Nat, n = 2", "⟨2, rfl⟩"),
    )
    shapes = ("let k := 2; ALIAS; DONE", "(let k := 2; ALIAS; DONE)", "ALIAS; let j := 3; DONE")
    aliases = ("let Nat := True", "let True := Nat")
    for (domain, term), shape, alias, lead, typed in itertools.product(
        proofs, shapes, aliases, (" ", "\n  "), (False, True)
    ):
        name = f"subtotal{len(expected)}"
        expected[name] = []
        proof = shape.replace("ALIAS", alias).replace("DONE", term)
        typ = f" : {domain}" if typed else ""
        text = f"def {name} : Nat :={lead}let _p{typ} := show {domain} from {proof}"
        lines.extend(text.splitlines())
        if alias == "let Nat := True":
            lines.append("  (sorry : Nat)")
            errors.append((len(lines), 4, "COR001"))
        else:
            lines.append("  let _p := (sorry : True); 6")
            lines.append(f"#guard {name} == 6")
    return "\n".join(lines) + "\n", expected, errors


class BindingResults(unittest.TestCase):
    def compare(self, reader):
        for generate in (charges, amounts, quantified):
            with self.subTest(generate.__name__):
                text, expected, errors = generate()
                result = reader(text)
                actual = [
                    (d["line"], d["column"], d["rule"])
                    for d in result["findings"]
                    if d["severity"] == "error"
                ]
                self.assertEqual(actual, errors)
                self.assertFalse(result["summary"]["uncertain_regions"])
                self.assertFalse(result["summary"].get("unconfirmed_checks"))
                units = result["files"][0]["declarations"]
                self.assertEqual({d["name"]: d["references"] for d in units}, expected)

    def test_source(self):
        self.compare(lambda text: assess({"Fees.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted(self):
        self.compare(evaluate)

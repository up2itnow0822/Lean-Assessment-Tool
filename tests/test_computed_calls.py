"""Match all program positions in calls through pairs, functions and local values."""

import shutil
import unittest
from itertools import product

from lean_assess.engine import assess
from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_signature_order import locations, references

ORIGINAL = (
    "post PROOF DATA",
    "(post) PROOF DATA",
    "(id post) PROOF DATA",
    "id post PROOF DATA",
    "(id (id post)) PROOF DATA",
    "(post : True → Nat → Nat) PROOF DATA",
    "(show True → Nat → Nat from post) PROOF DATA",
    "(let f := post; f) PROOF DATA",
    "let f := post; f PROOF DATA",
    "let f := (id post); f PROOF DATA",
    "let f := post PROOF; f DATA",
    "let f := post; let g := id f; g PROOF DATA",
    "post (amount := DATA) (ok := PROOF)",
    "(post (amount := DATA)) PROOF",
    "post (ok := PROOF) DATA",
    "(post (ok := PROOF)) DATA",
    "post PROOF <| DATA",
    "post PROOF $ DATA",
    "DATA |> post PROOF",
    "PROOF |> post <| DATA",
    "(PROOF |> post) DATA",
    "post (id PROOF) (id DATA)",
    "post (PROOF |> id) (DATA |> id)",
    "post (id <| PROOF) (id <| DATA)",
    "post (if True then PROOF else True.intro) (if True then DATA else 5)",
    "post (let p := PROOF; p) (let n := DATA; n)",
    "(fun p n => post p n) PROOF DATA",
    "let f := fun p n => post p n; f PROOF DATA",
    "(fun (p : True) (n : Nat) => post p n) PROOF DATA",
    "let f := fun (p : True) (n : Nat) => post p n; f PROOF DATA",
    "let f := fun p => post p; f PROOF DATA",
    "let f := fun (p : True) => post p; f PROOF DATA",
    "(if True then post else post) PROOF DATA",
    "let f := if True then post else post; f PROOF DATA",
    "let f := (post, post); f.1 PROOF DATA",
    "let f := (post, post).1; f PROOF DATA",
    "let pair := (post, post); let (f, _) := pair; f PROOF DATA",
    "let (f, _) := (post, post); f PROOF DATA",
    "let f := post (amount := DATA); f PROOF",
    "let f := (@post); f PROOF DATA",
    "@post PROOF DATA",
    "let f := id (a := post); f PROOF DATA",
    "let f := (id (a := post)); f PROOF DATA",
    "let f := id <| post; f PROOF DATA",
    "let f := post |> id; f PROOF DATA",
    "let f := id (post); f PROOF DATA",
    "let f := id (id post); f PROOF DATA",
    "let f := (post : True → Nat → Nat); f PROOF DATA",
    "let f := (show True → Nat → Nat from post); f PROOF DATA",
    "let f := (post); f PROOF DATA",
    "let f := @id _ post; f PROOF DATA",
    "let f := (post |> id); f PROOF DATA",
    "let f := (id <| post); f PROOF DATA",
    "(post |> id) PROOF DATA",
    "(id <| post) PROOF DATA",
    "(id (a := post)) PROOF DATA",
    "(id (α := True → Nat → Nat) post) PROOF DATA",
    "(id (post)) PROOF DATA",
)

MORE = (
    "(let showCall := post; id showCall) X Y",
    "let f := (id ((post : A → B → Nat))); f X Y",
    "let f := (id ((show A → B → Nat from post))); f X Y",
    "let f := (@id (A → B → Nat) post); f X Y",
    "let f := (post, post); f.2 X Y",
    "let f := (post, post); f.fst X Y",
    "let f := (post, post); f.snd X Y",
    "(post,post).1 X Y",
    "(post,post).2 X Y",
    "let f := (post, (post, post)); f.2.2 X Y",
    "let f := ((post, post),post); f.1.2 X Y",
    "let f := (flipSide, post); f.2 X Y",
    "let pair := (flipSide, post); let (_, g) := pair; g X Y",
    "let ((_, g), _) := ((flipSide,post), flipSide); g X Y",
    "let f := (post, post).snd; f X Y",
    "let f := id <| post; X |> f <| Y",
    "let f := (post |> id); X |> f $ Y",
    "let f := (if true then post else post); X |> f <| Y",
    "let f := (match true with | true => post | false => post); f X Y",
    "let f := fun a b => post a b; X |> f <| Y",
    "(fun a b => post b a) Y X",
    "(fun a => post a) X Y",
    "let f := fun a => post a; f X Y",
    "let f := fun a => post a; let g := f X; g Y",
    "let f := (post : A → B → Nat); let g := f X; g Y",
    "let f := id post; let g := id f; let a := g X; a Y",
    "let f := show A → B → Nat from post; f X Y",
    "let f := fun (a : A) (b : B) => post a b; f X Y",
    "let f := (id (id post)); (f X) Y",
    "let f := (id (id post)); f X <| Y",
    "X |> (id (id post)) <| Y",
    "Y |> (id (id post)) X",
    "X |> (post : A → B → Nat) <| Y",
    "(let f := (post,post); f.fst) X Y",
    "((post : A → B → Nat) X) Y",
    "let f := (post : A → B → Nat) X; f Y",
    "((id (id post)) X) Y",
    "let f := (id (id post)) X; f Y",
    "let f := id (id post); let j := (f X); j Y",
    "let f := fun a b => post a b; let j := f X; j Y",
    "let f := (post,post); let j := f.1 X; j Y",
    "let f := (post,post); X |> f.1 <| Y",
    "let f := @post; let j := X |> f; j Y",
    "let j := X |> post; j Y",
    "let j := post <| X; j Y",
    "let j := post $ X; j Y",
    "let j := post (second := Y); j X",
    "let j := (post : (first : A) → (second : B) → Nat); j (second := Y) (first := X)",
    "((if True then post else post) X) Y",
    "let f := if True then post else post; (f X) Y",
    "match true with | true => post X Y | false => 0",
)


def original():
    rows = [
        "set_option linter.unusedVariables false",
        "def secretCode : Nat := 8",
        "def post (ok : True) (amount : Nat) : Nat := amount",
    ]
    expected = []
    for i, expr in enumerate(ORIGINAL):
        line = f"def account{i} : Nat := " + expr.replace(
            "PROOF", "(let _internalReview := secretCode; sorry)"
        )
        rows.append(line.replace("DATA", "sorry"))
        expected.append((len(rows), line.index("DATA") + 1))
    return "\n".join(rows) + "\n", expected


def collection(order, style="let", repair=False, forms=MORE):
    a, b = ("True", "Nat") if order == 0 else ("Nat", "True")
    value = "7" if repair else "sorry"
    evidence = "True.intro" if repair else "sorry"
    if style == "let":
        p = f"(let _internalReview := secretCode; {evidence})"
        n = value
    else:
        p = f"(by let _internalReview := secretCode; exact {evidence})"
        n = f"(by exact {value})"
    x, y = (p, n) if order == 0 else (n, p)
    header = [
        "set_option linter.unusedVariables false",
        "def secretCode : Nat := 8",
        f"def post (first : {a}) (second : {b}) : Nat := " + ("second" if order == 0 else "first"),
        f"def flipSide (first : {b}) (second : {a}) : Nat := "
        + ("first" if order == 0 else "second"),
    ]
    rows = header.copy()
    expected = []
    for i, form in enumerate(forms):
        s = form.replace("A", a).replace("B", b).replace("X", x).replace("Y", y)
        code = f"def account{i} : Nat := " + s
        rows.append(code)
        if not repair:
            start = (
                code.index(n) if style != "let" else code.replace(p, "*" * len(p)).index("sorry")
            )
            expected.append((len(rows), code.index("sorry", start) + 1))
    if repair:
        rows.extend(f"#guard account{i} == 7" for i in range(len(forms)))
    return "\n".join(rows) + "\n", expected


def source(text):
    return assess({"Study.lean": text})


class Calculations(unittest.TestCase):
    def verify(self, read, example):
        code, expected = example
        report = read(code)
        self.assertEqual(locations(report), expected)
        self.assertEqual(gate(report, fail_on="error")["passed"], not expected)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertEqual(report["summary"].get("checks", 0), 0 if expected else len(MORE))
        self.assertFalse(any("secretCode" in edges for edges in references(report).values()))
        for fmt in ("text", "json", "sarif", "markdown", "html"):
            self.assertNotIn("_internalReview", render(report, fmt))

    def check(self, read):
        self.verify(read, original())
        for order, style, repair in product((0, 1), ("by", "let"), (False, True)):
            with self.subTest(order=order, style=style, repair=repair):
                self.verify(read, collection(order, style, repair))

    def test_source(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check(evaluate)

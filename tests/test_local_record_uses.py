"""A later call can constrain the fields of an untyped local record."""

import re
import shutil
import unittest

from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_binders import DEFINITIONS, expected_sites, verify_examples
from tests.test_record_inputs import OK, OP, PROOF

PREAMBLE = (
    DEFINITIONS
    + """def pay (c : Charge) := c.amount
def deposit (r : Receipt) := r.count
def price (cost : Nat) (h : True) := cost
def item (h : True) (cost : Nat) := cost
def fold (a : Nat) (_ : True) (b : Nat) := a + b
"""
)


def earlier_uses():
    for owner, tag, fee, field, empty in (
        ("Charge", "T", "pay", "amount", "emptyBill"),
        ("Receipt", "U", "deposit", "count", "emptyReceipt"),
    ):
        for expr in (
            f"let y : {owner} := x; y.{field}",
            f"let z := x; let y : {owner} := z; y.{field}",
            f"let n := {fee} x; n + 0",
            f"let n := {fee} x; if n == 0 then 0 else n",
            f"let n := {fee} x; let x := {empty}; n + x.{field}",
            f"let g := {fee}; let z := x; let x := 0; g z + x",
            f"let _ : {owner} := x; 6",
            f"({fee} x, 0).1",
            f"(show {owner} from x).{field}",
            f"(x : {owner}).{field}",
        ):
            yield f"let x := {tag}; {expr}"


def stored_uses():
    for array, fallback, fee, field in (
        ("stack", "T", "pay", "amount"),
        ("receiptStack", "U", "deposit", "count"),
    ):
        selector = f"{array}.getD"
        for body in (
            "let g := F (v₀ := x); g 0",
            "let f := F; let g := f (v₀ := x); 0 |> g",
            "let f := F; let g := f 0; x |> g",
            "let f := (fun i v => F i v); let g := f 0; g x",
            "let f := (fun i v => F i v); let g := f 0; x |> g",
            "let g := (fun i v => F i v) 0; g <| x",
            "(fun i v => F i v) 0 x",
            "(fun v i => F i v) x 0",
            "(fun i v => F i v) (v := x) 0",
            "(fun i v => F i v) 0 <| x",
            "x |> (fun i v => F i v) 0",
        ):
            yield f"let x := {fallback}; {fee} ({body.replace('F', selector)})"
        yield f"let x := {fallback}; let f := {selector} (v₀ := x); (f 0).{field}"


def mapped_uses():
    for literal, selector in (
        ("[x]", "headD"),
        ("#[x]", "getD 0"),
        ("#v[x]", "getD 0"),
        ("(some x)", "getD"),
    ):
        for tag, fallback, field in (
            ("T", "emptyBill", "amount"),
            ("U", "emptyReceipt", "count"),
        ):
            for term in ("ys", "(ys.map id)", "(ys.map (fun y => id y))"):
                yield (
                    f"let x := {tag}; let ys := {literal}; let g := {term}.{selector}; "
                    f"let z := {fallback} |> g; z.{field}"
                )


def local_amounts():
    yield from (
        "let x := let k := 9; by { exact V }; price x P",
        "let x := (let k := 9; by exact V); price x P",
        "let x := (by exact V); price x P",
        "let x := let k := 9; by { exact V }; let y := x; price y P",
        "let x := let k := 9; by { exact V }; let y := x; let x := 5; price y P",
        "let x := let k := 9; by { exact V }; let y := price x P; y",
        "let x := let k := 9; if true then (by exact V) else k; price x P",
        "let x := let k := 9; by { exact V }; fold x P 0",
        "let y := 9; let x := if true then (by exact V) else y; price x P",
        "let x := let k := 9; by { exact V }; x |> price (h := P)",
    )


def proof_locals():
    for tail in (
        "price V x",
        "item x V",
        "let y := x; price V y",
        "let y : True := x; price V y",
        "let y := x; let x := V; price x y",
        "let y := x; let x := V; item y x",
        "let _ : True := x; V",
        "if true then price V x else 1",
        "(item x) V",
        "item (h := x) (cost := V)",
        "let f := item x; f V",
        "let y := V; y |> price (h := x)",
        "let y := price V x; y",
        "price V (show True from x)",
        "price V (by exact x)",
        "let h := x; price V (by exact h)",
        "let w : True := (by exact x); price V w",
        "let v := (x : True); price V v",
        "let w : True := (by skip; exact x); item w V",
        "let w : True := by { exact x }; item w V",
        "let w : True := by { skip; exact x }; price V w",
        "price V (by { exact x })",
    ):
        yield f"let x := Q; {tail}"
    yield "let x := let k := (sorry : Nat); by { exact P }; price V x"
    yield "let x := let k := 9; by { exact V }; price x (by have _ : Nat := x; exact P)"
    yield "let x := let k := 9; by { exact V }; let h : x = x := by { exact rfl }; price x P"
    yield "let x := let k := 9; by { exact V }; let y := x; let x := Q; price y x"


def delayed_proof(proof):
    if proof == OK:
        return "let k := 1; by { exact True.intro }"
    source, answer = ("accountID", "sorry") if proof == PROOF else (OP, OK)
    return f"let _privateEntry := {source}; by {{ exact {answer} }}"


def cases():
    yield from proof_locals()
    yield from local_amounts()
    yield from earlier_uses()
    yield from stored_uses()
    yield from mapped_uses()


def build(value, proof, checks):
    lines: list[str] = [*PREAMBLE.splitlines()]
    slots = {
        "Q": delayed_proof(proof),
        "V": value,
        "P": proof,
        "T": f"⟨{value}, {proof}⟩",
        "U": f"⟨{proof}, {value}⟩",
    }
    for i, term in enumerate(cases()):
        body = re.sub(r"\b[TUVPQ]\b", lambda m: slots[m[0]], term)
        lines.append(f"def localUse{i} : Nat := {body}")
        if checks:
            lines.append(f"#guard localUse{i} == 6")
    return "\n".join(lines) + "\n", expected_sites(lines, value), {}


class LocalRecordUses(unittest.TestCase):
    def verify(self, read):
        verify_examples(self, read, build, len(list(cases())))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

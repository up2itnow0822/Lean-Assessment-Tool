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
structure Envelope where
  entry : Receipt
def enclosed (entry : Receipt) := entry.count
def price (cost : Nat) (h : True) := cost
def item (h : True) (cost : Nat) := cost
def fold (a : Nat) (_ : True) (b : Nat) := a + b
def halves (xs : List Nat) : List Nat × List Nat := (xs, xs)
def Prod.addFee (_ : List Nat × List Nat) (n : Nat) (_h : True) := n
def List.addFee (_ : List Nat) (_h : True) (n : Nat) := n
def List.adjust (_ : List Nat × List Nat) (_h : True) (_ : List Nat) (n : Nat) := n
def Sum.addFee (_ : List Nat × List Nat ⊕ Nat) (_h : True) (n : Nat) := n
theorem signBill (w : True) : True := w
theorem signFirst (w : True) (n : Nat) : True := w
theorem signInvoice (n : Nat) (w : True) : True := w
abbrev Trip.Pass := List Nat × List Nat
def bills := [3, 4]
def totals := halves bills
def rebates : (List Nat × List Nat) ⊕ Nat := Sum.inr 2
def annual : Trip.Pass ⊕ Nat := Sum.inr 2
def named : _root_.Trip.Pass ⊕ Nat := Sum.inr 2
def quoted : Trip.«Pass» ⊕ Nat := Sum.inr 2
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


def proof_tactic(proof, delayed=False):
    source, answer = ("accountID", "sorry") if proof == PROOF else (OP, OK)
    binding = "let k := 9" if proof == OK else f"let _privateEntry := {source}"
    if delayed:
        return f"{binding}; by {{ exact {answer} }}"
    return f"by {{ {binding}; exact {answer} }}"


def late_results():
    for tail in (
        "price V (id x)",
        "price V (@id True x)",
        "price V (by exact id x)",
        "price V (by apply x)",
        "price V (by { apply x })",
        "price V (x |> id)",
        "let y := id x; price V y",
        "let y := id x; let x := V; price x y",
        "let y : True := by { exact x }; price V y",
        "price V (by have p := x; exact p)",
        "price V (if true then x else True.intro)",
        "price V (match false with | true => True.intro | false => x)",
        "let y := if true then x else True.intro; price V y",
        "let y := (by exact id x : True); price V y",
        "let id := fun (p : True) => p; price V (id x)",
    ):
        yield f"let x := B; {tail}"
        yield f"let x := Q; {tail}"
    for tail in (
        "price (id x) P",
        "price (@id Nat x) P",
        "price (x |> id) P",
        "price (by exact id x) P",
        "let y : Nat := by { exact x }; price y P",
        "let y := x; let z : Nat := by { exact y }; price z P",
        "let y := (by exact id x : Nat); price y P",
        "let id := fun (_ : Nat) => True.intro; price x (id x)",
        "let id := fun (_ : Nat) => True.intro; price x (by exact id x)",
        "let y := x; price y (by have _ : Nat := x; exact P)",
        "let y := if true then x else 1; price y P",
        "let y := (show Nat from x); price y P",
    ):
        yield f"let x := (let n := 7; V); {tail}"


def forwarded():
    for tail in (
        "price V (signInvoice 1 x)",
        "price V (signInvoice (w := x) (n := 5))",
        "price V (by exact signInvoice 5 x)",
        "price V (by assumption)",
        "price V (by { assumption })",
        "let q := fun (_n : Nat) => x; price V (q 5)",
        "let q := fun (_n : Nat) => (by exact x); price V (q 5)",
        "let q := fun h => id h; price V (q x)",
        "let q := fun (h : True) => (by exact h); price V (q x)",
        "let q := fun a => a; price V (q x)",
        "let q : True → True := id; price V (q x)",
        "price V ((fun p => p) x)",
        "price V ((λ p => p) x)",
        "price V (x |> fun p => p)",
        "let y := PProd.mk V x; price y.fst (PProd.snd y)",
        "let y := PProd.mk x V; item (PProd.fst (self := y)) y.snd",
        "let y : PProd Nat True := PProd.mk V x; price y.1 (@PProd.snd Nat True y)",
        "let y : PProd True Nat := PProd.mk x V; item (y |> _root_.PProd.fst) y.2",
        "let y : PProd Nat True := ⟨V, x⟩; price y.fst y.snd",
        "let y : PProd True Nat := by { exact ⟨x, V⟩ }; price y.2 y.1",
        "let y : PProd True Nat := .mk x V; item y.1 y.2",
        "let y : PProd Nat True := { snd := x, fst := V }; price y.1 y.2",
        "let y := (⟨x, V⟩ : PProd True Nat); item y.fst y.snd",
    ):
        yield f"let x := (B); {tail}"
    for tail in (
        "price ((fun n => n) x) P",
        "price ((fun (n : Nat) => by exact n) x) P",
        "let q := fun (_n : Nat) => (by exact x); price (q 5) P",
        "let q := fun (_ : Nat) => x; price (q 0) P",
        "let q : Nat → Nat := id; price (q x) P",
        "let q := PProd.mk x (show True from P); price (PProd.fst q) (PProd.snd q)",
        "let w := (B); price x (by assumption)",
        "price x (signInvoice x P)",
        "let signInvoice := fun (_ : Nat) => True.intro; price x (signInvoice x)",
    ):
        yield f"let x := (let _amount := 7; V); {tail}"
    yield "let q := fun (_n : Nat) => (B); price V (q 0)"
    yield "let q := fun (x : True) => (by exact x); price V (q P)"
    yield "let q := fun (_n : Nat) => (by exact V); price (q 0) P"
    yield "price ((fun (_n : Nat) => by exact V) 0) P"
    yield "let q := fun x => x; price (q (by exact V)) P"
    yield "let q := fun (_n : Nat) => id (by exact V); price (q 0) P"
    yield "let q := fun n => id n; price (q V) P"
    yield "let q := fun (n : Nat) => (by exact n); price (q V) P"


def saved_proofs():
    for helper in ("signBill", "fun z => z", "fun z => id z", "fun z => (by exact z)"):
        for call in ("f h", "h |> f", "f <| h", "by exact f h", "by apply f; exact h"):
            yield f"let h := (B); let g := {helper}; let f := g; price V ({call})"
    for tail in (
        "let y := id h; price V (by assumption)",
        "let y := (by exact h); price V (by assumption)",
        "let y := (id h : True); price V (by assumption)",
        "let f := signBill; let y := f h; price V (by assumption)",
        "let f := fun z => z; let y := (by apply f; exact h); price V (by assumption)",
        "let f := fun z => (by exact z); let y := f h; price V (by assumption)",
        f"let y := (by let _privateEntry := {OP}; exact h); price V (by assumption)",
        f"let y := (let _privateEntry := {OP}; h); price V (by assumption)",
        "let f := signBill; let signBill := 0; item (f h) (signBill + V)",
        "let f := signInvoice; price V (f (w := h) (n := 1))",
        "let f := signInvoice 1; price V (f h)",
        "let f := signFirst; let n := V; price (0 + n) (by apply f; exact h; exact n)",
        "let g (_ : Nat) := h; let f := g; item (f 1) V",
        "let g (_ : Nat) := h; let q n := g n; let f := q; price V (f 2)",
        "price V (by first | exact h | trivial)",
        "price V (by apply signBill; exact h)",
        "price V (by apply signBill; first | exact h | trivial)",
        "let f := fun y => y; let g := fun v => f v; price V (by apply g; exact h)",
        "let f := fun y => y; let g := fun v => f v; price V (by apply g; assumption)",
        "let n := V; price (n + 0) (by { apply signInvoice; exact n; assumption })",
        "let f := signBill; price V (by apply f; apply signBill; exact h)",
        "price V (by\n  apply signBill\n  assumption)",
    ):
        yield f"let h := (B); {tail}"
    for body in ("f v", "by exact f v", "signBill (f v)", "let w := f v; w"):
        yield f"let h := (B); let f := fun y => y; let g := fun v => ({body}); price V (g h)"
    for expr in ("x + 0", "0 + x", "x * 1", "[x, 0].sum", "List.sum [0, x]", "(some x).getD 3"):
        for call in (f"price ({expr}) (by assumption)", f"item (by assumption) ({expr})"):
            yield f"let ok := True.intro; let x := V; {call}"
        yield f"let x := V; let h := (B); price ({expr}) (by apply signBill; assumption)"
        yield f"let x := V; price ({expr}) (by first | exact x | trivial)"
    for head in ("f h :=", "f := fun h =>"):
        yield f"let {head} (let _privateEntry := {OP}; h); price V (f True.intro)"
    yield "let x := V; let v := x; let x := (B); price (v + 0) (by assumption)"
    yield "let x := (B); let x := V; price (0 + x) (by assumption)"
    yield "let x := V; price (x + 0) (by apply signInvoice (w := P); exact x)"
    yield "let signBill := fun (_ : Nat) => P; let f := signBill; let x := V; price x (f x)"


def local_functions():
    for kind in ("let", "have"):
        for typ, start, caller in (
            ("True", "(B)", "price V"),
            ("Nat", "(let _base := 9; V)", "price"),
        ):
            for head, body, arg in (
                ("h", "h", "x"),
                ("h", "id h", "x"),
                ("h", "(by exact h)", "x"),
                (f"(h : {typ})", "h", "x"),
                (f"(h : {typ})", "(by exact h)", "x"),
                (f"(h : {typ}) : {typ}", "h", "x"),
                ("(_n : Nat)", "x", "0"),
                ("(_n : Nat)", "(by exact x)", "0"),
            ):
                applied = f"{caller} (accept {arg})"
                if typ == "Nat":
                    applied += " P"
                yield f"let x := {start}; {kind} accept {head} := {body}; {applied}"


def product_locals():
    for term, get, field, fallback in (
        ("T", "pay", "amount", "emptyBill"),
        ("U", "deposit", "count", "emptyReceipt"),
    ):
        for tail in (
            f"let y := (x, 0); {get} y.1",
            f"let y := (x, 0); {get} y.fst",
            f"let y := (0, x); {get} y.2",
            f"let y := (0, x); {get} y.snd",
            f"let y := (x, 0); let (t, k) := y; {get} t + k",
            f"let (t, k) := (x, 0); {get} t + k",
            f"let ⟨t, k⟩ := (x, 0); {get} t + k",
            f"{get} (x, 0).1",
            f"let y := (1,x,0); {get} y.2.1",
            f"let y := (0,(x,1)); {get} y.snd.fst",
            f"let (i, (t, j)) := (0,(x,0)); {get} t + i + j",
            f"let y := (0,x); let z := y; let y := 0; {get} z.snd + y",
            f"let y := if true then x else {fallback}; y.{field}",
            f"let y := match true with | true => x | false => {fallback}; y.{field}",
            f"let y := (x,0); {get} (Prod.fst y)",
            f"let y := (x,0); {get} (id y).1",
            f"let y := Prod.mk 0 x; {get} y.2",
            f"let y := (x,0); {get} (id y.fst)",
            f"let y := ((x,0),1); {get} (y.1).1",
        ):
            yield f"let x := {term}; {tail}"


def projected_amounts():
    for tail in (
        "let y := (x, 0); price y.1 P",
        "let y := (0, x); price y.snd P",
        "let (y, _) := (x, 0); price y P",
        "price (x, 0).1 P",
        "let y := Prod.mk x 0; price y.fst P",
        "let y := id (0, x); price y.snd P",
        "let y := (x, 0); price (id y).fst P",
        "let y := (0, x, 1); price y.2.1 P",
        "let y := PProd.mk x (show True from P); price y.fst y.snd",
    ):
        yield f"let x := (let _k := 88; V); {tail}"
    for tail in (
        "let y := PProd.mk V x; price y.fst y.snd",
        "let y := PProd.mk x V; item y.fst y.snd",
        "let y := PProd.mk (snd := x) (fst := V); price y.fst y.snd",
        "let y := PProd.mk V x; let z := y.snd; price y.fst z",
        "let y := PProd.mk V x; let x := y.fst; price x y.snd",
        "price V (PProd.mk 9 x).snd",
    ):
        yield f"let x := B; {tail}"


def written_updates():
    """The assigned record keeps its original roles through nested blocks."""
    for typ, args, field in (
        ("PProd Nat True", "V, P", "fst"),
        ("PProd True Nat", "P, V", "snd"),
        ("Charge", "V, P", "amount"),
        ("Receipt", "P, V", "count"),
    ):
        start = f"Id.run do\n  let mut entry : {typ} := ⟨{args}⟩"
        result = f"  return entry.{field}"
        for step in (
            f"  entry := ⟨{args}⟩",
            f"  if true then entry := ⟨{args}⟩",
            f"  for _ in [0] do\n    for _ in [1] do\n      entry := ⟨{args}⟩",
            f"  if true then\n    entry := .mk {args.replace(', ', ' ')}",
        ):
            yield "\n".join((start, step, result))
    yield """Id.run do
  let entry : Receipt := ⟨P, V⟩
  if true then
    let mut entry : Receipt := entry
    entry := ⟨P, V⟩
    let _ := entry.count
  let mut entry : Charge := ⟨V, P⟩
  entry := ⟨V, P⟩
  return entry.amount"""
    yield """Id.run do
  let mut entry : Charge := ⟨V, P⟩
  let packet : Envelope := { entry := ⟨P, V⟩ }
  let _ := enclosed (entry := ⟨P, V⟩)
  entry := ⟨packet.entry.count, True.intro⟩
  return entry.amount"""


def method_receivers():
    """The receiver is the full product or sum, including in an inline call."""
    yield "Prod", "totals.addFee V P"
    yield "Prod", "(halves bills).addFee V P"
    yield "Prod", "let saved := halves bills; saved.addFee V P"
    yield "List", "(halves bills).1.addFee P V"
    yield "List", "totals.snd.addFee P V"
    for receiver in ("rebates", "annual", "named", "quoted"):
        yield "Sum", f"{receiver}.addFee P V"


def cases():
    for _, call in method_receivers():
        yield call
    yield "bills.adjust totals P V"
    yield from projected_amounts()
    yield from product_locals()
    yield from late_results()
    yield from forwarded()
    yield from saved_proofs()
    yield from local_functions()
    yield from written_updates()
    yield from proof_locals()
    yield from local_amounts()
    yield from earlier_uses()
    yield from stored_uses()
    yield from mapped_uses()


def build(value, proof, checks):
    lines: list[str] = [*PREAMBLE.splitlines()]
    slots = {
        "Q": proof_tactic(proof, delayed=True),
        "B": proof_tactic(proof),
        "V": value,
        "P": proof,
        "T": f"⟨{value}, {proof}⟩",
        "U": f"⟨{proof}, {value}⟩",
    }
    for i, term in enumerate(cases()):
        body = re.sub(r"\b[TUVPQB]\b", lambda m: slots[m[0]], term)
        lines.extend(f"def localUse{i} : Nat := {body}".splitlines())
        if checks:
            lines.append(f"#guard localUse{i} == 6")
    methods = {f"localUse{i}": owner + ".addFee" for i, (owner, _) in enumerate(method_receivers())}
    return "\n".join(lines) + "\n", expected_sites(lines, value), methods


class LocalRecordUses(unittest.TestCase):
    def test_source(self):
        verify_examples(self, source, build, len(list(cases())))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        verify_examples(self, evaluate, build, len(list(cases())))

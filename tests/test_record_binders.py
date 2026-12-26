"""Check record fields against the use that determines their order."""

import re
import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_fallbacks import HEADER
from tests.test_record_inputs import OK, PROOF, SENSITIVE_PROOF, SENSITIVE_VALUE, VALUE
from tests.test_signature_order import locations, references

DEFINITIONS = (
    HEADER
    + """def noneLeft : Option (Array Charge) := none
def receiptStack : Array Receipt := #[]
def ticketAt := receiptStack.getD
def drawers : Array (List Charge) := #[]
def contents := drawers.getD
def recordOne (x : Receipt) : Option Charge := some (convert x)
def namedSlots (i : Nat) (left : Charge) (right : Receipt) :=
  if i == 0 then left else convert right
def Charge.addFee (x : Charge) (n : Nat) (_ : True) := x.amount + n
def Receipt.addFee (x : Receipt) (_ : True) (n : Nat) := x.count + n
def chargeAt (n : Nat) (x : Charge) := n + x.amount
def receiptAt (n : Nat) (x : Receipt) := n + x.count
def approved (_ : True) (x : Charge) := x.amount
"""
)


def calls():
    for fn in (
        "stack.getD 0",
        "Array.getD stack 0",
        "fromArray 0",
        "defer charges",
        "(stack[0]?).getD",
        "(charges.head?).getD",
        "(charges.map id).headD",
        "charges.reverse.headD",
        "(fun (xs : List Charge) => xs.headD) charges",
    ):
        yield f"(fun f => f T) ({fn})"
        yield f"(fun x => {fn} x) T"
        yield f"let x := T; {fn} x"
        yield f"let x := T; let f := {fn}; f x"
        yield f"let x := T; (x |> {fn} : Charge)"
    for fn in ("stack.getD", "(stack.getD)", "fromArray", "selectAt stack"):
        yield f"let f := {fn} (v₀ := T); f 0"
        yield f"let g := {fn}; let f := g (v₀ := T); f 0"
    yield from (
        "(fun (xs : List Charge) => xs.headD) charges T",
        "(fun (xs : List Charge) => xs.headD) charges <| T",
        "(fun (xs : Array Charge) => xs.getD) stack (v₀ := T) (i := 0)",
        "(fun f => let y := T; f y) charges.headD",
        "(fun f => convert (f U)) receipts.headD",
        "(fun (f : Receipt → Receipt) => convert (f U)) receipts.headD",
        "U |> (fun x => convert (show Receipt from x))",
        "(fun x => charges.headD x) <| (id T)",
        "charges.headD |> (fun f => f T)",
        "(fun f => T |> f) (stack.getD 0)",
        "(fun f => f T) <| (charges.map id).headD",
        "let x := U; let id := convert; x |> (fun y => id y)",
        "let x := T; (fun f => f x) <| defer charges",
        "(contents 0 [T]).head!",
        "let x := T; Array.getD (v₀ := x) stack 0",
        "let x := T; @Array.getD Charge stack 0 x",
        "let x := T; List.headD (fallback := x) charges",
        "let x := T; namedSlots (left := x) 0 emptyReceipt",
        "let x := U; namedSlots (right := x) 1 emptyBill",
        "let x := U; let namedSlots := convert; namedSlots x",
        "let x := U; let y := x; let x := emptyBill; convert y",
        "let x := U; let f := receipts.headD; let receipts := charges; convert (f x)",
        "let x := T; let ⟨a,p⟩ : Charge := x; ⟨a, p⟩",
        "let x := T; match true with | true => x | false => emptyBill",
    )


def same_field():
    yield from (
        "(x : Charge)",
        "show Charge from x",
        "let y : Charge := x; y",
        "(fun x => x) x",
        "(fun (x : Charge) => x) x",
        "if false then emptyBill else x",
        "let t := [x]; t.head!",
        "let t := #[x]; t[0]!",
        "let y := x; charges.headD y",
        "charges.headD (id x)",
        "let f := (fun a => id a); f x",
        "let f : Charge → Charge := id; f x",
    )


def opposite_fields():
    yield from (
        "convert (x : Receipt)",
        "convert (show Receipt from x)",
        "let y : Receipt := x; convert y",
        "(fun y => convert y) x",
        "(fun (y : Receipt) => convert y) x",
        "let t := [x]; convert t.head!",
        "let f := (fun a => convert a); f x",
        "let f : Receipt → Charge := convert; f x",
        "let f := fun (r : Receipt) => convert r; f x",
        "let x := x; convert x",
    )


def selections():
    yield from (
        "[T].head?.getD emptyBill",
        "[T].toArray[0]?.getD emptyBill",
        "(noneLeft.getD #[T])[0]!",
        "let xs := [T]; xs.headD emptyBill",
        "let xs := [T]; xs.getD 0 emptyBill",
        "let xs := [T]; xs.getLastD emptyBill",
        "let xs := [T]; xs[0]?.getD emptyBill",
        "let xs := #[T]; xs.reverse[0]?.getD emptyBill",
        "let xs := [T]; List.headD xs emptyBill",
        "let xs := [T]; (xs.head?).getD emptyBill",
        "let xs := [T]; let ys := xs.reverse; ys.headD emptyBill",
        "let xs := [T]; let y := xs.headD; y emptyBill",
        "let xs := [U]; convert (xs.headD emptyReceipt)",
        "let xs := #[T, T]; xs.getD 1 emptyBill",
        "#[T, T].reverse[0]?.getD emptyBill",
        "[T].toArray[0]?.getD T",
        "let x := M; charges.headD x",
        "let x := N; convert (receipts.headD x)",
    )


def mapped():
    yield from (
        "[T].map (id (α := Charge))",
        "[T].map (@id Charge)",
        "[T].reverse.map id",
        "[T].filterMap verifyOne",
        "[T].filterMap some",
        "[T].flatMap List.singleton",
        "[T].flatMap (fun v => [v])",
        "[T].flatMap (fun v => [v,v])",
        "[U].filterMap recordOne",
        "[U].flatMap (fun v => [convert v])",
        "[M].filterMap (fun x => some x)",
        "[N].map (fun x => let id := convert; id x)",
        "[U].map (fun x => (fun y => convert y) <| x)",
        "contents 0 [T]",
        "let load := contents 0; load [T]",
        "let load := drawers.getD; load 0 [T]",
    )


def saved_selections():
    """The function's remaining slots survive storage, projection and partial application."""
    for binder, token, stack, read in (
        ("let", "T", "stack", "chargeAt"),
        ("have", "U", "receiptStack", "receiptAt"),
    ):
        initial = f"{binder} x := {token}; "
        get = stack + ".getD"
        for stored, select in (
            (f"({get},0)", "f.1"),
            (f"(0,{get})", "f.snd"),
            (f"[{get}]", "f[0]"),
            (f"#[{get}]", "(f[0]'(by decide))"),
        ):
            prefix = initial + f"let f := {stored}; "
            yield prefix + f"{read} 0 ({select} 0 x)"
            yield prefix + f"let g := {select} 0; {read} 0 (x |> g)"
            yield prefix + f"let g := {select} (v₀ := x); {read} 0 (g 0)"
            yield prefix + f"let g := {select}; let h := g 0; {read} 0 (h <| id x)"
        yield initial + f"let f := ({get},0); {read} 0 (f.fst 0 x)"
        yield initial + f"let f := ({get},0); let g := Prod.fst f (v₀ := x); {read} 0 (g 0)"
    yield "let f := [(stack.getD,0)]; chargeAt 0 (f[0].1 0 T)"
    yield "have y := U; let pair := (stack.getD,y); receiptAt 0 pair.2"
    yield "let y := U; let pair := (stack.getD,y); receiptAt 0 pair.snd"


def projected_lambdas(initial, token, get, read):
    """A projected helper still has its own parameters after a partial call."""
    lookup = f"fun i t => {get} i t"
    pair = initial + f"let f := ({lookup},3); "
    yield pair + f"{read} 0 (f.1 0 x)"
    yield pair + f"{read} 0 (x |> (Prod.fst f) 0)"
    yield pair + f"let g := (Prod.fst f) 0; {read} 0 (g x)"
    yield pair + f"let (g, _) := f; {read} 0 (g 0 x)"
    yield initial + f"let f := (fun i => {get} i,3); let g := (id f).1 0; {read} 0 (g x)"
    yield initial + f"let f := fun n t => n + {read} 0 t; f 0 x"
    yield f"let f := (0,{lookup},3); {read} 0 (f.snd.fst 0 {token})"
    yield initial + f"let f := [{lookup},fun n v => {get} n v]; {read} 0 (f[1] 0 x)"


def saved_lambdas():
    """Infer a formal only from a typed use that still refers to that formal."""
    for binder, token, stack, read, field, empty in (
        ("have", "T", "stack", "chargeAt", "amount", "emptyBill"),
        ("let", "U", "receiptStack", "receiptAt", "count", "emptyReceipt"),
    ):
        initial = f"{binder} x := {token}; "
        get = stack + ".getD"
        for body in (
            f"{read} n (id t)",
            f"{read} 0 ({get} n (id t))",
            f"({get} n t).{field}",
            f"{get} n t |>.{field}",
            f"let c := {get} n t; {read} 0 c",
            f"have y := id t; {read} n y",
            f"if n == 0 then {read} n t else 0",
        ):
            yield initial + f"let f := (fun n t => {body}); f 0 x"
            yield initial + f"let f := (fun n => fun t => {body}) 0; x |> f"
        yield initial + f"let f := fun t => {get} 0 t; {read} 0 (f x)"
        yield initial + f"let f := fun t n => {get} n t; let g := f x; {read} 0 (g 0)"
        yield initial + f"let f := fun n => {get} n; let g := f 0; {read} 0 (g x)"
        yield initial + f"let f (n : Nat) := {get} n; {read} 0 (f 0 x)"
        yield initial + f"let f := fun n t => {read} n t; let h := f (t := x); h 0"
        yield from projected_lambdas(initial, token, get, read)
        yield from delayed_inputs(initial, empty, field)
    yield (
        "let x := U; let id := fun (_ : Nat → Charge → Nat) => receiptAt; "
        "let f := chargeAt; (id f) 0 x"
    )
    yield "let f := fun n t => chargeAt n t; let h := f (t := T); h 0"
    yield "let id := convert; let f := fun n t => chargeAt n (id t); f 0 U"
    yield "have y := U; let f := fun n t => let t := convert t; chargeAt n t; f 0 y"
    yield (
        "let y := U; let g := stack.getD; let t := y; let y := emptyBill; "
        "chargeAt (receiptAt 0 t) (g 0 y)"
    )
    yield "have x := T; have h : True := P; approved h (stack.getD 0 x)"
    yield "have x := T; approved P (stack.getD 0 x)"
    yield "let g := fun n t => chargeAt n t; have _h : True := P; g 0 T"
    yield "let g := fun n => fun t => receiptAt n t; let _h (_ : Nat) : True := P; g 0 U"
    yield "let g := [(stack.getD,0)]; have h (_ : Nat) : True := P; approved (h 0) (g[0].1 0 T)"
    yield "let g := fun n t => chargeAt n t; have g : Nat → Receipt → Nat := receiptAt; g 0 U"
    yield (
        "let g := fun n t => chargeAt n t; have g (_ : Nat) (_ : Receipt) : True := P; "
        "approved (g 0 ⟨P, 6⟩) T"
    )
    yield (
        "have x := T; let y := some x; let g := y.getD; "
        "have h (_ : Nat) : True := P; approved (h 0) (g emptyBill)"
    )


def delayed_inputs(initial, empty, field):
    """A later fallback fixes the element type captured by an earlier getter."""
    option = initial + "let y := some x; "
    yield option + f"let g := y.getD; ((id g) {empty}).{field}"
    yield option + f"let g := (0,y.getD,0); (g.snd.fst {empty}).{field}"
    yield option + f"let g := (y.getD,0); let (h, _) := g; (h {empty}).{field}"
    yield initial + f"let y := [x]; let g := (0,y.headD,0); (g.2.1 {empty}).{field}"
    yield initial + f"let y := [x]; let g := (0,(y.headD,0)); (g.snd.fst {empty}).{field}"
    yield (
        initial
        + f"let y := [x]; let g := [y.headD,y.headD]; ((g[1]'(by simp [g])) {empty}).{field}"
    )
    yield option + f"let g := y.getD; (g {empty}).{field}"
    yield option + f"let g := y.getD; let z := {empty}; (z |> g).{field}"
    yield option + f"let g := y.getD; let y := {empty}; (g (id y)).{field}"
    yield option + f"let g := (y.getD,0); (g.1 <| id {empty}).{field}"
    yield option + f"let g := (y.getD,0); (Prod.fst g {empty}).{field}"
    yield option + f"let g := [(y.getD,0)]; ((g[0]'(by simp [g])).1 {empty}).{field}"
    yield option + f"let g := [y.getD]; ((g[0]'(by simp [g])) {empty}).{field}"
    yield option + f"let g := fun t => y.getD t; (g {empty}).{field}"
    yield option + f"let g := fun _ => y.getD; (g () {empty}).{field}"
    yield option + f"let g := (y.getD,0); let y := [0]; let h := Prod.fst g; (h {empty}).{field}"
    yield option + f"let g := [y.getD]; let h := g.head (by simp [g]); (h {empty}).{field}"
    yield initial + f"let y := [x]; let g := id y.headD; (g {empty}).{field}"
    yield initial + f"let y := #[x]; let g t := y.getD 0 t; (g {empty}).{field}"
    yield initial + f"let y := #v[x]; let g := (0,y.getD 0); let h := g.2; (h {empty}).{field}"


def forms():
    for expr in (*saved_selections(), *saved_lambdas()):
        yield expr, "Nat", ""
    for expr in (*calls(), *selections()):
        yield expr, "Charge", ".amount"
    for token, bodies in (("T", same_field()), ("U", opposite_fields())):
        for body in bodies:
            yield f"let x := {token}; {body}", "Charge", ".amount"
            yield f"(fun x => {body}) {token}", "Charge", ".amount"
            yield f"[{token}].map (fun x => {body})", "List Charge", ".head!.amount"
    for expr in mapped():
        yield expr, "List Charge", ".head!.amount"


def delayed_getters(token, empty):
    """The last argument can supply the record type for a literal inside a getter."""
    for literal, method in (
        (f"[{token}]", "headD"),
        (f"#[{token}]", "getD 0"),
        (f"(some {token})", "getD"),
    ):
        yield f"(let xs := {literal}; id (xs.map id)).{method} {empty}"
        yield f"let xs := {literal}; (id xs).{method} {empty}"
        yield f"{empty} |> {literal}.{method}"
        yield f"let read := {literal}.{method}; read {empty}"
        yield f"let read := {literal}.{method}; let get := read; {empty} |> get"
        yield f"let xs := {literal}; xs.{method} <| {empty}"
        yield f"let xs := {literal}; let ys := xs.map (fun a => a); ys.{method} {empty}"
    yield f"([{token}].headD) <| {empty}"
    yield f"#[{token}].getD 0 <| {empty}"
    yield f"(#v[{token}].getD 0) <| {empty}"
    yield f"(let xs := #v[{token}]; (xs.map (fun a => id a))).getD 0 {empty}"
    yield f"let xs := (some {token}); xs.getD {empty}"
    yield f"let xs := (some {token}); let ys := xs; ys.getD {empty}"
    yield f"[{token}, {token}].reverse[0]?.getD {empty}"
    yield f"#[{token}].reverse[0]?.getD {empty}"
    yield f"{empty} |> (#[{token}].getD 0)"
    yield f"let read := #[{token}].getD; let first := read 0; first {empty}"
    yield f"let read := #[{token}].getD; {empty} |> read 0"
    yield f"let xs := #v[{token}]; let first := xs.getD 0; first {empty}"
    yield f"let xs := [some {token}]; xs.head!.getD {empty}"
    yield f"let xs := #[some {token}]; xs[0]!.getD {empty}"
    yield f"let f := #[{token}].getD (v₀ := {empty}); f 0"
    yield f"let f := Array.getD (v₀ := {empty}) #[{token}]; f 0"
    yield f"let f := #v[{token}].getD (default := {empty}); f 0"
    yield f"let f := [{token}].getD; let g := f (fallback := {empty}); g 0"
    yield f"let f := #[{token}].getD (i := 0); {empty} |> f"
    yield f"let xs := [{token}]; let ys := xs; let xs := [0]; ys.headD {empty}"
    yield f"let v := {token}; let xs := [v]; xs.headD {empty}"
    yield f"let v := {token}; let xs := #[v]; xs.getD 0 {empty}"
    yield f"let v := {token}; let xs := some v; xs.getD {empty}"


def method_inputs():
    """The selected value must keep its namespace after an unannotated declaration."""
    for token, typ, empty in (("T", "Charge", "emptyBill"), ("U", "Receipt", "emptyReceipt")):
        for method in ("xs.headD", "xs.getD 0", "xs[0]?.getD"):
            yield f"let xs := [{token}]; {method} {empty}", typ
        yield f"[{token}].head?.getD {empty}", typ
        for expr in delayed_getters(token, empty):
            yield expr, typ
    yield "T |> (fun x => fromArray 0 x)", "Charge"
    yield "T |> (fun x => defer charges x)", "Charge"
    yield "U |> (fun x => ticketAt 0 x)", "Receipt"
    yield "(fun f => f T) (stack.getD 0)", "Charge"
    yield "let x := U; let f := receipts.headD; f x", "Receipt"
    yield "let x := U; let id := convert; id x", "Charge"
    yield (
        "let some := fun (r : Receipt) => Option.some (convert r); let xs := some U; "
        "xs.getD emptyBill",
        "Charge",
    )
    yield "(fun x => charges.headD x) T", "Charge"
    yield "let xs := [U]; convert xs.head!", "Charge"


def expected_sites(lines, value):
    if value not in (VALUE, SENSITIVE_VALUE):
        return []
    marker = "sorry" if value == VALUE else "IO.Process.output"
    return [
        (i, pos.start() + value.index(marker) + 1)
        for i, line in enumerate(lines, 1)
        for pos in re.finditer(re.escape(value), line)
    ]


def build(value, proof, checks=True):
    slots = {
        "P": proof,
        "T": f"⟨{value}, {proof}⟩",
        "U": f"⟨{proof}, {value}⟩",
        "M": f"⟨emptyBill.addFee {value} {proof}, {proof}⟩",
        "N": f"⟨{proof}, emptyReceipt.addFee {proof} {value}⟩",
    }
    lines: list[str] = [*DEFINITIONS.splitlines()]
    methods = {}
    for i, (expr, typ, field) in enumerate(forms()):
        name = f"charge{i}"
        body = re.sub(r"\b[TUMNP]\b", lambda match: slots[match[0]], expr)
        lines.append(f"def {name} : {typ} := {body}")
        if ".addFee" in body:
            methods[name] = "Charge.addFee" if "emptyBill.addFee" in body else "Receipt.addFee"
        if checks:
            lines.append(f"#guard ({name}{field}) == 6")
    for i, (expr, typ) in enumerate(method_inputs()):
        body = re.sub(r"\b[TU]\b", lambda match: slots[match[0]], expr)
        args = f"{value} {proof}" if typ == "Charge" else f"{proof} {value}"
        lines.append(f"def selected{i} := {body}")
        lines.append(f"def fee{i} := selected{i}.addFee {args}")
        methods[f"fee{i}"] = typ + ".addFee"
        if checks:
            lines.append(f"#guard fee{i} == 12")
    return "\n".join(lines) + "\n", expected_sites(lines, value), methods


def verify_examples(test, read, make, checks):
    """Check the exact data sites, privacy, gates and a repair in both readers."""

    def inspect(value, proof, baseline=None):
        text, expected, methods = make(value, proof, value != VALUE)
        report = read(text, baseline)
        links = references(report)
        test.assertFalse(any("accountID" in row for row in links.values()))
        for name, method in methods.items():
            test.assertEqual([ref for ref in links[name] if ref.endswith(".addFee")], [method])
        test.assertEqual(report["summary"]["uncertain_regions"], 0)
        test.assertEqual(locations(report), expected if value == VALUE else [])
        security = [(f["line"], f["column"]) for f in report["findings"] if f["rule"] == "SEC004"]
        test.assertEqual(security, expected if value == SENSITIVE_VALUE else [])
        test.assertEqual(gate(report, thresholds={"security": 100})["passed"], not security)
        for form in ("json", "text", "html", "markdown", "sarif"):
            test.assertNotIn("_privateEntry", render(report, form))
        return report

    draft = inspect(VALUE, PROOF)
    test.assertFalse(gate(draft, fail_on="error")["passed"])
    fixed = inspect("6", OK, draft)
    test.assertTrue(gate(fixed, fail_on="error")["passed"])
    test.assertEqual(fixed["summary"]["checks"], checks)
    resolved = fixed["comparison"]["resolved_findings"]
    test.assertEqual(sum(f["rule"] == "COR001" for f in resolved), len(locations(draft)))
    hidden = inspect("6", SENSITIVE_PROOF, fixed)
    test.assertEqual(hidden["score"], fixed["score"])
    test.assertEqual(references(hidden), references(fixed))
    inspect(SENSITIVE_VALUE, OK, fixed)


class RecordBinders(unittest.TestCase):
    def test_conflicting_layouts_remain_uncertain(self):
        for source_term in (
            "let f := fun n t => chargeAt n t + receiptAt 0 t; f 0 x",
            "let f := [fun n t => chargeAt n t, fun n t => receiptAt n t]; f[0] 0 x",
        ):
            body = f"let x := ⟨{VALUE}, {VALUE}⟩; {source_term}"
            report = source(DEFINITIONS + f"def unresolved : Nat := {body}\n")
            self.assertEqual(locations(report), [])
            self.assertGreater(report["summary"]["uncertain_regions"], 0)

    def verify(self, read):
        verify_examples(self, read, build, len(list(forms())) + len(list(method_inputs())))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

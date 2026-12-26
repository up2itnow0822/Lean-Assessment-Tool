"""Check which method a saved or mapped lookup selects, including function aliases."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_inputs import OK, OP, PROOF, SENSITIVE_PROOF, SENSITIVE_VALUE, VALUE
from tests.test_signature_order import locations, references

HEADER = """abbrev City := Nat → Nat
abbrev Coast := Nat → Nat
def accountID := 83
def City.quote (rate : City) (_valid : True) (miles : Nat) := rate miles
def Coast.quote (rate : Coast) (miles : Nat) (_valid : True) := rate miles + 20
def City.change (rate : City) : Coast := rate
def Coast.change (rate : Coast) : City := rate
def base : City := fun miles => miles + 2
def outlying : Coast := base
def price (n : Nat) : City := fun miles => miles + n
def rates : List City := [base]
def tariffs : List Coast := [outlying]
def offers : Array City := #[base]
def tickets : Vector City 1 := #v[base]
def discount : Option City := some base
def saved := rates.map (·.change)
def fetch (xs : List City) := xs.headD base
def carried (xs : List City) := (xs.map (·.change)).headD base
def fixed (xs : List City) := (xs.map City.change).headD base
def move (r : City) := r.change
def grouped (r : City) := (r).change
def convert := fun (r : City) => r.change
def regional := fun (r : City) => if false then outlying else r
def choose (xs : List City) (nonempty : xs ≠ []) := xs.head nonempty
def lookup (xs : Array City) := xs.getD 0
def alternative (xs : Option City) := xs.getD
def first := List.headD rates
def last := fun (xs : Vector City 1) => xs.back
structure Voucher where
  fee : Nat
def Voucher.quote (v : Voucher) (_ok : True) (miles : Nat) := v.fee + miles
def spare : Voucher := ⟨2⟩
def wallet : List Voucher := [spare]
def pack : Array Voucher := #[spare]
def seats : Vector Voucher 1 := #v[spare]
def gift : Option Voucher := some spare
def pick (xs : List Voucher) := xs.headD
def chosen (xs : List Voucher) := xs.headD spare
def prefer := fun (xs : List Voucher) => xs.headD spare
def selectLater := fun (xs : List Voucher) => xs.headD
def voucher := wallet.headD
def indexLater (xs : Array Voucher) := xs.getD
def groupedGet (xs : Vector Voucher 1) := (xs.getD 0) spare
def lookupLater := fun (xs : Option Voucher) => (xs.map id).getD
def withFallback (xs : Option Voucher) := (xs |>.getD) spare
def indexed (xs : List Voucher) := ((xs.map id).getD) 0 spare
def quoted := fun (xs : Array City) => xs.getD
def copied := base
def changed := outlying
def chargeLater := (rates.map (·.change)).headD
def relay {α : Type} (x : α) := x
abbrev Miles := Nat
abbrev Kilometres := Nat
def Miles.quote (n : Miles) (_ok : True) (fee : Nat) := n + fee
def Kilometres.quote (n : Kilometres) (fee : Nat) (_ok : True) := n + fee + 20
def Miles.adjust (n : Miles) : Kilometres := n
def lengthInMiles : Miles := 2
def distance : Kilometres := lengthInMiles
def trips : List Miles := [lengthInMiles]
def adjust (n : Miles) := n.adjust
def measured (n : Nat) : Miles := n
def bins : Array (List Miles) := #[trips]
def records : List (List City) := [rates]
"""
METHODS = {"City.quote", "Coast.quote", "Voucher.quote", "Miles.quote", "Kilometres.quote"}
DATA_FIRST = {"Coast", "Kilometres"}


def ascriptions():
    # An ascription on an already typed value checks compatibility. A
    # polymorphic call can instead consume its expected type as an input.
    for expr in (
        "(base : Coast)",
        "(rates.head! : Coast)",
        "(rates[0] : Coast)",
        "(rates.headD outlying : Coast)",
        "(List.headD (α := City) rates base : Coast)",
        "(id (α := City) base : Coast)",
        "(price 2 : Coast)",
        "if true then base else outlying",
        "match false with | true => base | false => outlying",
        "let x := outlying; let x := x.change; x",
    ):
        yield expr, "City"
    for expr in (
        "show Coast from base",
        "(List.headD rates outlying : Coast)",
        "(id base : Coast)",
        "let x : Coast := base; x",
        "let x := outlying; (x : City)",
        "if true then outlying else base",
        "(base.change : City)",
        "(fun r => r.change) base",
        "by exact outlying",
        "(@id Coast base : City)",
    ):
        yield expr, "Coast"


def mapped_rates():
    # A dot on an untyped binder can wait until a getter's fallback is known.
    # The explicit input, explicit output and inferred input need separate cases.
    for mapper in (
        "(·.change)",
        "(fun r => r.change)",
        "(fun | r => r.change)",
        "(fun r => let x := r; x.change)",
        "(fun r => let x := r.change; x)",
        "(fun r => (r).change)",
        "(fun r => by exact r.change)",
        "(fun r => id r.change)",
    ):
        table = f"rates.map {mapper}"
        yield f"({table}).headD base", "City"
        yield f"({table}).head (by decide)", "Coast"
        yield f"({table}).getLastD outlying", "Coast"
        yield f"let xs := {table}; xs.headD base", "City"
    for expr in (
        "(rates.map City.change).headD base",
        "(rates.map (α := City) (·.change)).headD base",
        "(rates.map (β := Coast) id).headD base",
        "(rates.map (α := Coast) id).head!",
        "(rates.map (fun (r : City) => r.change)).headD base",
        "(rates.map (@id Coast)).head!",
        "(rates.map (fun r => (r : Coast))).headD base",
        "(rates.map (fun r => show Coast from r)).head!",
        "(rates.map (fun r => if true then r else outlying)).head!",
        "saved.headD base",
        "(tariffs.map (·.change)).headD outlying",
        "offers.getD (α := Coast) 0 base",
        "(tickets.map (·.change)).back",
        "(discount.map (·.change)).get (by decide)",
    ):
        yield expr, "Coast"
    for expr in (
        "(rates.reverse.map (fun | r => r)).headD outlying",
        "(rates.map (α := City) (fun r => (r : Coast))).headD base",
        "(rates.map (fun r => r.change.change)).head!",
        "(tariffs.map (·.change)).head!",
        "(offers.map (·.change)).getD 0 base",
        "(discount.map (·.change)).getD base",
        "(tickets.map (·.change)).getD 0 base",
        "let r := (rates.map (·.change)).headD base; (r : Coast)",
    ):
        yield expr, "City"
    for fallback in ("base", "(price 2)", "(id base)", "(rates.head!)", "(let x := base; x)"):
        yield f"(List.map (·.change) rates).headD {fallback}", "City"


def helper_calls():
    # `lookup` and `alternative` accept a fallback after taking the collection.
    # `choose` needs its nonempty proof before returning the rate.
    for call in (
        "fetch rates",
        "carried rates",
        "choose rates (by decide)",
        "lookup offers base",
        "alternative discount base",
        "quoted offers 0 base",
        "first base",
        "last tickets",
    ):
        yield "", f"({call}).quote ARG", "City"
    for call in ("fixed rates", "move base", "grouped base", "convert base", "regional base"):
        yield "", f"({call}).quote ARG", "Coast"


def vouchers():
    for call in (
        "pick wallet spare",
        "chosen wallet",
        "prefer wallet",
        "selectLater wallet spare",
        "voucher spare",
        "indexLater pack 0 spare",
        "groupedGet seats",
        "lookupLater gift spare",
        "withFallback gift",
        "indexed wallet",
    ):
        yield "", f"({call}).quote ARG", "Voucher"
        yield call, "rate.quote ARG", "Voucher"


def aliases():
    for expr in (
        "base",
        "copied",
        "let x := base; x",
        "(rates : List Coast)[0]",
        "(rates.map (fun r => by exact (r : Coast))).head (by decide)",
        "((rates.map (·.change)).headD) base",
        "let get := (rates.map (·.change)).headD; get base",
        "let get := (offers.map (·.change)).getD; get 0 base",
        "(rates.map (fun r => (r.change, r).1)).headD base",
        "(rates.map (fun r => (id r).change)).headD base",
        "(rates.map (fun r => if true then r else r.change)).headD outlying",
        "(rates.map (fun r => match true with | true => r | false => outlying)).headD base",
        "(rates.filterMap (fun r => some r.change)).headD base",
        "(rates.flatMap (fun r => [(r, r.change).2])).headD base",
        "(discount.bind (fun r => some (by exact r.change))).getD base",
    ):
        yield expr, "City"
    for expr in (
        "outlying",
        "changed",
        # A file-level def has fixed the fallback type. A local let
        # in the same expression as its call can still infer it.
        "chargeLater base",
        "chargeLater outlying",
        "(rates.map (fun (r : City) => (r.change : City))).getD 0 base",
        "(discount.bind (fun r => some (if true then r.change else base))).getD base",
        "(rates.filterMap (fun r => some (if false then outlying else r))).headD base",
        "(rates.flatMap (fun r => [if true then r else outlying])).headD base",
        "(rates.map (fun r => match true with | true => r | false => outlying)).headD outlying",
    ):
        yield expr, "Coast"


def distances():
    # Two abbreviations of Nat have methods with opposite proof positions.
    for expr in (
        "lengthInMiles",
        "(lengthInMiles : Kilometres)",
        "(measured 2 : Kilometres)",
        "let x := (lengthInMiles : Kilometres); x",
        "((@relay Miles distance) : Kilometres)",
        "(((fun (x : Miles) => x) distance) : Kilometres)",
        "((show Miles from distance) : Kilometres)",
        "(trips : List Kilometres)[0]",
        "trips.headD distance",
    ):
        yield expr, "Miles"
    for expr in (
        "distance",
        "(distance : Miles)",
        "(adjust lengthInMiles : Miles)",
        "((relay (α := Kilometres) lengthInMiles) : Miles)",
        "show Kilometres from lengthInMiles",
    ):
        yield expr, "Kilometres"


def selections():
    # The optional index waits for a fallback. A call on the known list,
    # or a completed application with its own type, has already selected it.
    for expr in (
        "trips.head?.getD distance",
        "((id lengthInMiles : Miles) : Kilometres)",
        "((List.headD [lengthInMiles]) lengthInMiles : Kilometres)",
        "((let x := lengthInMiles; x) : Kilometres)",
        "measured trips[0]",
        "measured [distance][0]!",
        "bins[0][0]",
        "bins[0]![0]!",
        "id bins[0][0]",
        "(distance |> (List.getD trips 0) : Kilometres)",
        "(distance |> (trips |> List.headD) : Kilometres)",
        "((fun xs => List.headD xs lengthInMiles) [distance] : Kilometres)",
        "(trips |> (fun (xs : List Miles) => xs.headD lengthInMiles) : Kilometres)",
    ):
        yield expr, "Miles"
    for expr in (
        "trips[0]?.getD distance",
        "(trips[0]?).getD distance",
        "bins[0][0]?.getD distance",
        "(List.headD [lengthInMiles] lengthInMiles : Kilometres)",
        "((let x := lengthInMiles; id x) : Kilometres)",
        "(trips |> List.headD (fallback := lengthInMiles) : Kilometres)",
        "(trips |> (fun xs => xs.headD lengthInMiles) : Kilometres)",
        "((fun xs => xs.headD lengthInMiles) <| trips : Kilometres)",
    ):
        yield expr, "Kilometres"


def converter_calls():
    for expr in (
        "base |> rates.headD",
        "base |> (offers.getD 0)",
        "base |> (rates.map (·.change)).headD",
        "id records[0][0]",
        "records[0]![0]",
        "let fn := rates.getD 0; outlying |> fn",
        "(rates.map (fun (x : City) => x |> (fun y => y.change))).headD base",
        "(rates.map (fun x => (fun y => y.change) <| x)).headD base",
    ):
        yield expr, "City"
    for converter in (
        "let f := City.change; f x",
        "let f := City.change; let g := f; g x",
        "let f := City.change; x |> f",
        "let f : City → Coast := City.change; f x",
        "let f := fun (y : City) => y.change; f x",
        "let f := @id Coast; f x",
        "x |> (fun (y : City) => y.change)",
    ):
        table = f"(rates.map (fun x => {converter}))"
        yield f"{table}.headD base", "Coast"
        yield f"{table}[0]!", "Coast"
    yield "outlying |> (rates.map (·.change)).headD", "Coast"
    yield "records[0][0]?.getD outlying", "Coast"


def cases():
    yield from vouchers()
    for expr, owner in (*aliases(), *distances(), *selections(), *converter_calls()):
        yield expr, "rate.quote ARG", owner
    yield from helper_calls()
    for expr, owner in (*ascriptions(), *mapped_rates()):
        yield expr, "rate.quote ARG", owner
    for expr, owner in ascriptions():
        if expr.startswith("by "):
            continue
        # A direct dot needs the parameter type before the application finishes.
        if expr == "(fun r => r.change) base":
            expr = "(fun (r : City) => r.change) base"
        yield "", f"({expr}).quote ARG", owner
        yield "", f"({expr}) |>.quote ARG", owner
    for table, owner in (("rates", "City"), ("tariffs", "Coast")):
        yield "", f"({table}.map (·.quote ARG)).head!", owner
        yield "", f"(List.map (·.quote ARG) {table}).head!", owner
        yield "", f"({table} |>.map (·.quote ARG)).head!", owner
        yield "", f"({table}.map (fun | x => x.quote ARG)).head!", owner


def program(value, proof):
    rows: list[str] = [*HEADER.splitlines()]
    expected = {}
    sites = []
    for i, (expr, usage, owner) in enumerate(cases()):
        name = f"trip{i}"
        if expr:
            rows.append(f"def cached{i} := {expr}")
            usage = usage.replace("rate.quote", f"cached{i}.quote")
        args = (value, proof) if owner in DATA_FIRST else (proof, value)
        rows.append(f"def {name} := " + usage.replace("ARG", " ".join(args)))
        expected[name] = owner + ".quote"
        if value in (VALUE, SENSITIVE_VALUE):
            key = "sorry" if value == VALUE else OP
            sites.append((len(rows), rows[-1].index(value) + value.index(key) + 1))
        if value != VALUE:
            amount = 28 if owner in DATA_FIRST else 8
            rows.append(f"#guard {name} == {amount}")
    return "\n".join(rows) + "\n", expected, sites


class RateSelection(unittest.TestCase):
    def review(self, reader):
        original, links, holes = program(VALUE, PROOF)
        draft = reader(original)
        self.assertEqual(locations(draft), holes)
        self.assertFalse(gate(draft, fail_on="error")["passed"])
        fixed = reader(program("6", OK)[0], baseline=draft)
        self.assertEqual(locations(fixed), [])
        self.assertEqual(fixed["summary"]["checks"], len(links))
        self.assertTrue(gate(fixed, fail_on="error")["passed"])
        self.assertEqual(
            sum(f["rule"] == "COR001" for f in fixed["comparison"]["resolved_findings"]), len(holes)
        )
        proof = reader(program("6", SENSITIVE_PROOF)[0])
        self.assertEqual(proof["score"]["dimensions"], fixed["score"]["dimensions"])
        self.assertEqual(references(proof), references(fixed))
        public, _, risks = program(SENSITIVE_VALUE, OK)
        data = reader(public)
        alerts = [(f["line"], f["column"]) for f in data["findings"] if f["rule"] == "SEC004"]
        self.assertEqual(alerts, risks)
        self.assertFalse(gate(data, thresholds={"security": 100})["passed"])
        for report in (draft, fixed, proof, data):
            self.check_methods(report, links)

    def check_methods(self, report, links):
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        refs = references(report)
        for name, target in links.items():
            self.assertEqual(METHODS.intersection(refs[name]), {target}, name)
            self.assertNotIn("accountID", refs[name])
        for fmt in ("text", "markdown", "json", "sarif", "html"):
            self.assertNotIn("_privateEntry", render(report, fmt))

    def test_source(self):
        self.review(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4")
    def test_compiler(self):
        self.review(evaluate)

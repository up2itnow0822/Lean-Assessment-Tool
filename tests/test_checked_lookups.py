"""Treat the bound on a lookup separately from the inputs of the selected value."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

HEADER = """abbrev Piece := Nat
abbrev Pallet := Nat
def Piece.freight (n : Piece) (_ : True) (fee : Nat) := n + fee
def Pallet.freight (n : Pallet) (fee : Nat) (_ : True) := n * fee
def List.freight (xs : List Piece) (_ : True) (fee : Nat) := xs.sum + fee
def Array.freight (xs : Array Pallet) (fee : Nat) (_ : True) : Nat := xs.toList.sum * fee
def proofTag := 17
def one : Piece := 5
def bulk : Pallet := 5
def pieces : List Piece := [one]
def loads : Array Pallet := #[bulk]
def bins : Vector Piece 1 := #v[one]
def stock : List Piece × Array Pallet := (pieces, loads)
def weights : Piece × Pallet := (one, bulk)
def savedFreight := stock.fst.freight
def savedArrayFreight := stock.snd.freight
def boxed : Prod (Vector Piece 1) (Array Pallet) := (bins, loads)
def nested : Nat × List Piece × Array Pallet := (4, pieces, loads)
def shipments : List (List Piece × Array Pallet) := [stock]
def saved := stock
def inferred := (pieces, loads)
def built := Prod.mk pieces loads
def catalog : Nat → List Piece × Array Pallet := fun _ => stock
abbrev Inventory := List Piece × Array Pallet
def inventory : Inventory := stock
theorem inRange : 0 < pieces.length := by decide
abbrev Small := True → Nat → Nat
abbrev Large := Nat → True → Nat
def add : Small := fun _ n => n + 5
def multiply : Large := fun n _ => n * 5
def Small.freight (f : Small) (fee : Nat) (_ : True) := f True.intro fee
def Large.freight (f : Large) (_ : True) (fee : Nat) := f fee True.intro
abbrev DoubleRate := True → Nat → Nat
def DoubleRate.freight (f : DoubleRate) (_ : True) (fee : Nat) := 2 * f True.intro fee
def tariffs : Small × DoubleRate := (add, add)
def reversedRates : DoubleRate × Small := (add, add)
abbrev Retail := Small × DoubleRate
abbrev Wholesale := DoubleRate × Small
def priceList (x : Small × DoubleRate) : Small × DoubleRate := x
def bulkList (x : DoubleRate × Small) : DoubleRate × Small := x
def priceAlias := priceList
def Prod.prices (x : Small × DoubleRate) : Small × DoubleRate := x
def marked {α : Type} (_ : α) (x : Small × DoubleRate) : Small × DoubleRate := x
def printed : Nat → Retail := fun _ => tariffs
def combined (x : Small × DoubleRate) (y : DoubleRate × Small) :
    (Small × DoubleRate) × DoubleRate × Small := (x,y)
def selectRate := @Prod.snd Small DoubleRate
def localRates : List Small := [add]
def remoteRates : Vector Large 1 := #v[multiply]
def ratePair : Small × Large := (add, multiply)
def menu : Array (Small × Large) := #[ratePair]
def columns : List Small × Array Large := (localRates, #[multiply])
def shelves : Array (List (Small × Large)) := #[[ratePair]]
def rates : List Small × Vector Large 1 := (localRates, remoteRates)
def rateFolders : List (List Small × Vector Large 1) := [rates]
def tariffSheets : List (Vector Large 1) := [remoteRates]
def localRate := localRates[0]'BOUND
def remoteRate := getElem remoteRates 0 BOUND
"""

MISSING = "(by exact sorry)"
OP = "IO.Process.output"
DATA = f"(let _calculation := {OP}; 7)"
PRIVATE = f"(let _receipt := {OP}; True.intro)"
BOUND = f"(by let _boundNote := {OP}; decide)"
METHODS = {
    name + ".freight"
    for name in ("Piece", "Pallet", "Small", "Large", "DoubleRate", "List", "Array")
}


def selections():
    """The annotation on a completed lookup can check two reducible aliases."""
    for left, right in (
        ("pieces", "loads"),
        ("stock.1", "stock.2"),
        ("stock.fst", "stock.snd"),
        ("(Prod.fst stock)", "(Prod.snd stock)"),
        ("boxed.1", "boxed.2"),
        ("nested.2.1", "nested.2.2"),
        ("shipments[0].1", "shipments[0].2"),
        ("saved.1", "saved.2"),
        ("inferred.1", "inferred.2"),
        ("built.fst", "built.snd"),
        ("(catalog 0).1", "(catalog 0).2"),
        ("inventory.1", "inventory.2"),
        ("(0,pieces,loads).2.1", "(0,pieces,loads).2.2"),
        ("(stock : List Pallet × Array Piece).1", "(stock : List Pallet × Array Piece).2"),
    ):
        yield f"({left}[0]'BOUND : Pallet)", "Piece"
        yield f"({right}[0]' BOUND : Piece)", "Pallet"
    yield "pieces[0]'inRange", "Piece"
    yield "(stock.1[0] : Pallet)", "Piece"
    yield "let v := stock.2[0]'BOUND; v", "Pallet"
    yield "id (pieces,loads).1.getD 0 bulk", "Piece"
    yield "Option.getD (pieces,loads).1.head? bulk", "Piece"
    yield "stock.1[0]?.getD bulk", "Pallet"
    yield "stock.2[0]?.getD one", "Piece"
    yield "getElem (h := BOUND) (i := 0) (xs := stock.2)", "Pallet"
    yield "show Piece from stock.2[0]", "Piece"


def callbacks():
    for item, method, answer in (
        ("localRate", "Small.freight", 12),
        ("remoteRate", "Large.freight", 35),
        ("localRates[0]", "Small.freight", 12),
        ("remoteRates[0]", "Large.freight", 35),
        ("ratePair.1", "Small.freight", 12),
        ("ratePair.snd", "Large.freight", 35),
        ("menu[0].fst", "Small.freight", 12),
        ("shelves[0][0].2", "Large.freight", 35),
        ("(menu[0]'BOUND).1", "Small.freight", 12),
        ("(columns.snd.back BOUND)", "Large.freight", 35),
        ("let (f,_) := ratePair; f", "Small.freight", 12),
        ("let ratePair := (multiply,add); ratePair.fst", "Large.freight", 35),
        ("let f := menu[0].2; f", "Large.freight", 35),
        ("(rates.1[0]'BOUND)", "Small.freight", 12),
        ("(rates.2[0]'BOUND)", "Large.freight", 35),
        ("(rateFolders[0].1[0]'BOUND)", "Small.freight", 12),
        ("(tariffSheets[0][0]'BOUND)", "Large.freight", 35),
        ("let f := tariffSheets[0][0]'BOUND; f", "Large.freight", 35),
        ("(localRates[0])", "Small.freight", 12),
        ("(remoteRates[0])", "Large.freight", 35),
        ("(getElem localRates 0 BOUND)", "Small.freight", 12),
        ("(GetElem.getElem remoteRates 0 BOUND)", "Large.freight", 35),
        ("let f := localRates[0]'BOUND; f", "Small.freight", 12),
        ("let f := rates.2[0]'BOUND; f", "Large.freight", 35),
    ):
        # These methods and their underlying callbacks take opposite input orders.
        yield item, "", answer, answer == 12
        yield item + ".freight", method, answer, answer != 12
    yield "id (localRates[0]'BOUND)", "", 12, True
    yield "id menu[0].2", "", 35, False
    yield "Prod.fst menu[0]", "", 12, True
    yield "@Prod.snd Small Large ratePair", "", 35, False
    yield "let f := menu[0].1.freight; f", "Small.freight", 12, False


def named_fields():
    """Selecting a collection and selecting its element need different receivers."""
    for base in ("stock", "(stock)", "nested.snd", "shipments[0]", "(catalog 0)", "inventory"):
        yield base + ".fst.freight", "List.freight", 12, True
        yield base + ".snd.freight", "Array.freight", 35, False
    yield "stock |>.fst.freight", "List.freight", 12, True
    yield "id stock.fst.freight", "List.freight", 12, True
    yield "let stock := (loads,pieces); stock.fst.freight", "Array.freight", 35, False
    yield "let f := stock.fst.freight; f", "List.freight", 12, True
    yield "savedFreight", "", 12, True
    yield "savedArrayFreight", "", 35, False
    yield "let (x,_) := weights; x.freight", "Piece.freight", 12, True
    yield "let (_,x) := weights; x.freight", "Pallet.freight", 35, False
    # Both function abbreviations take the same arguments. Their methods do not.
    for term in (
        "(tariffs : DoubleRate × Small).fst",
        "let (x,_) : DoubleRate × Small := tariffs; x",
        "let (x,_) := (tariffs : DoubleRate × Small); x",
    ):
        yield term + ".freight", "Small.freight", 12, False
    for term in (
        "(show DoubleRate × Small from tariffs).fst",
        "let (x,_) := (show DoubleRate × Small from tariffs); x",
        "let f := @Prod.fst DoubleRate Small; (f tariffs)",
        "(selectRate tariffs)",
    ):
        yield term + ".freight", "DoubleRate.freight", 24, True


def returned_products():
    """An annotation checks a fixed return type but can constrain a choice or identity."""
    for producer, item, other, alias, direct, opposite in (
        ("priceList", "tariffs", "reversedRates", "Wholesale", "Small", "DoubleRate"),
        ("bulkList", "reversedRates", "tariffs", "Retail", "DoubleRate", "Small"),
    ):
        checked = f"{opposite} × {direct}"
        call = f"{producer} {other}"
        pick = f"if false then {item} else {other}"
        for term in (
            f"({call} : {checked}).fst",
            f"(@{call} : {alias}).1",
            f"({producer} (x := {other}) : {alias}).fst",
            f"let (f,_) : {checked} := {call}; f",
            f"let ⟨f,_⟩ : {alias} := {other} |> {producer}; f",
            f"let table := {call}; table.fst",
            f"match ({call} : {checked}) with | (f, _) => f",
            f"({pick}).fst",
            f"let (f,_) := {pick}; f",
            f"(match false with | true => {call} | false => {other}).1",
            f"(if false then (by exact {other}) else {item}).fst",
            f"let table := if false then {item} else (by exact {other}); table.fst",
            f"(match false with | true => (by exact {other}) | false => {item}).1",
        ):
            yield term, direct
        for term in (
            f"(show {checked} from {call}).fst",
            f"let table : {checked} := {call}; table.fst",
            f"(id {item} : {checked}).fst",
            f"(({pick}) : {alias}).fst",
        ):
            yield term, opposite
    for term in (
        "(priceAlias reversedRates : Wholesale).fst",
        "(tariffs.prices : Wholesale).fst",
        "(@marked Nat 1 reversedRates : Wholesale).fst",
        "(marked 1 tariffs : Wholesale).fst",
        "(printed 0 : Wholesale).fst",
        "(let price (p : Retail) : Retail := p; price tariffs : Wholesale).fst",
        "((combined tariffs reversedRates).1 |> Prod.fst)",
        "(combined tariffs reversedRates : Wholesale × Retail).fst.fst",
    ):
        yield term, "Small"
    for term in (
        "let f := combined tariffs; (f reversedRates : Wholesale × Retail).2.fst",
        "let (_,f,_) : Wholesale × Retail := combined tariffs reversedRates; f",
        "match combined tariffs reversedRates with | (_,⟨f,_⟩) => f",
    ):
        yield term, "DoubleRate"


def invoices(value, proof, bound):
    rows = HEADER.replace("BOUND", bound).splitlines()
    expected = {}
    positions = []
    calls = []
    for i, (term, owner) in enumerate(selections()):
        rows.append(f"def chosen{i} := " + term.replace("BOUND", bound))
        first = owner == "Piece"
        calls.append((f"chosen{i}.freight", owner + ".freight", 12 if first else 35, first))
    for term, owner in returned_products():
        first = owner == "DoubleRate"
        calls.append((term + ".freight", owner + ".freight", 24 if first else 12, first))
    for i, (term, method, answer, first) in enumerate([*calls, *callbacks(), *named_fields()]):
        key = f"invoice{i}"
        args = f"{proof} {value}" if first else f"{value} {proof}"
        row = f"def {key} := " + term.replace("BOUND", bound) + " " + args
        rows.append(row)
        if value in (MISSING, DATA):
            needle = "sorry" if value == MISSING else OP
            positions.append((len(rows), row.index(value) + value.index(needle) + 1))
        if value != MISSING:
            rows.append(f"#guard {key} == {answer}")
        expected[key] = {method} if method else set()
    return "\n".join(rows) + "\n", positions, expected


class CheckedLookups(unittest.TestCase):
    def check_reader(self, read):
        draft, sites, methods = invoices(
            MISSING, "(let _receipt := proofTag; sorry)", "(by let _boundNote := proofTag; sorry)"
        )
        dirty = read(draft)
        self.assertEqual(locations(dirty), sites)
        self.assertFalse(gate(dirty, fail_on="error")["passed"])
        clean = read(invoices("7", "True.intro", "(by decide)")[0], baseline=dirty)
        private = read(invoices("7", PRIVATE, BOUND)[0], baseline=clean)
        self.assertEqual(private["score"], clean["score"])
        self.assertEqual(references(private), references(clean))
        self.assertEqual(private["comparison"]["new"], 0)
        self.assertEqual(private["comparison"]["resolved"], 0)
        self.assertTrue(gate(private, thresholds={"security": 100})["passed"])
        code, positions, _ = invoices(DATA, "True.intro", "(by decide)")
        data = read(code)
        self.assertEqual(
            [(f["line"], f["column"]) for f in data["findings"] if f["rule"] == "SEC004"],
            positions,
        )
        self.assertFalse(gate(data, thresholds={"security": 100})["passed"])
        for report in (clean, private, data):
            self.assertEqual(locations(report), [])
            self.assertEqual(report["summary"]["checks"], len(methods))
        for report in (clean, dirty, private, data):
            self.check_programs(report, methods)

    def check_programs(self, report, methods):
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        direct = references(report)
        for key, targets in methods.items():
            self.assertEqual(set(direct[key]) & METHODS, targets, key)
        for names in direct.values():
            self.assertNotIn("proofTag", names)
        for fmt in ("html", "json", "text", "markdown", "sarif"):
            output = render(report, fmt)
            self.assertNotIn("_receipt", output)
            self.assertNotIn("_boundNote", output)

    def test_source(self):
        self.check_reader(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)

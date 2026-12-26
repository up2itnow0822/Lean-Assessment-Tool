"""A projection uses the receiver at that position, even through local shadowing."""

import shutil
import unittest

from lean_assess.model import Source
from lean_assess.proofs import project
from lean_assess.render import render
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

PICKS = """abbrev Piece := Nat
abbrev Pallet := Nat
def Piece.swap (n : Piece) : Pallet := n + 1
def Pallet.swap (n : Pallet) : Piece := n + 2
def pieces : List Piece := [3]
def loads : Array Pallet := #[6]
def one : Piece := 2
def bulk : Pallet := 8
def stock : List Piece × Array Pallet := (pieces, loads)
def crates : List (List Piece) := [pieces]
def firstPick := (pieces[0]?.map (·.swap)).getD bulk
def secondPick := (stock.2[0]?.map (·.swap)).getD (by exact one)
def groupPick := (crates[0].head?.map (·.swap)).getD (by exact bulk)
def localPick := let pieces := loads; (pieces[0]?.map (·.swap)).getD one
def namedPick :=
  let stock : Array Pallet × List Piece := (loads,pieces)
  (stock.1[0]?.map (·.swap)).getD one
def heldPick := let stock := (loads,pieces); (stock.2.head?.map (·.swap)).getD bulk
def postponed := (pieces,loads).2[0]?.getD (by exact bulk)
def defaulted := stock.1.head?.getD (by exact bulk)
def paid := stock.1[0]?.getD (by let _entry := IO.Process.output; exact one)
def privateCheck := pieces[0]'(by let _private := (stock.2[0]?.map (·.swap)).getD one; decide)
#guard firstPick == 4
#guard secondPick == 8
#guard groupPick == 4
#guard localPick == 8
#guard namedPick == 8
#guard heldPick == 4
#guard postponed == 6
#guard defaulted == 3
#guard paid == 3
#guard privateCheck == 3
"""

LINKS = {
    "firstPick": ["Piece.swap", "bulk", "pieces"],
    "secondPick": ["Pallet.swap", "one", "stock"],
    "groupPick": ["Piece.swap", "bulk", "crates"],
    "localPick": ["Pallet.swap", "loads", "one"],
    "namedPick": ["Pallet", "Pallet.swap", "Piece", "loads", "one", "pieces"],
    "heldPick": ["Piece.swap", "bulk", "loads", "pieces"],
    "postponed": ["bulk", "loads", "pieces"],
    "defaulted": ["bulk", "stock"],
    "paid": ["one", "stock"],
    "privateCheck": ["pieces"],
}

METHODS = """abbrev Full := Nat → Nat → True → Nat
abbrev Flat := Nat → Nat → Nat → True → Nat
def Full.bill (r : Full) (n : Nat) (_ : True) := r n 0 True.intro
def Flat.bill (r : Flat) (_ : True) (n : Nat) := r n 0 0 True.intro
def rates : List Full := [fun n m _ => n + m]
def books : Array Flat := #[fun x y z _ => x + y + z]
def paid := rates[0].bill (let _charge := IO.Process.output; 5) True.intro
def incomplete := rates[0].bill (by exact sorry) True.intro
def held := let f := books[0].bill True.intro; f (by exact sorry)
def localRate := let rates := books; rates[0].bill True.intro (by exact sorry)
def index (i : Fin (let rates := books; rates[0].bill True.intro (by exact sorry))) := i.val
def grouped := (books[0]).bill True.intro 9
def withList (xs : List Nat) (n : Nat) (_ : True) := xs.length + n
def spaced := withList [0] (by exact sorry) True.intro
#guard paid == 5
#guard grouped == 9
"""

METHOD_LINKS = {
    "paid": ["Full.bill", "rates"],
    "incomplete": ["Full.bill", "rates"],
    "held": ["Flat.bill", "books"],
    "localRate": ["Flat.bill", "books"],
    "index": ["Flat.bill", "books"],
    "grouped": ["Flat.bill", "books"],
    "spaced": ["withList"],
}

COMPONENTS = """def memo := 17
def List.fare (_ : List Nat) (_ : True) (n : Nat) := n + 1
def Sum.fare (_ : List Nat ⊕ Array Nat) (n : Nat) (_ : True) := n + 2
def leftRoute := Sum.inl (β := Array Nat) [2]
def rightRoute := _root_.Sum.inr (α := List Nat) #[11]
def routes : (List Nat ⊕ Array Nat) × List Nat := (leftRoute, [3])
def selectRoute := @Prod.fst (List Nat ⊕ Array Nat) (List Nat)
def selected := (selectRoute routes).fare (by exact sorry) True.intro
def checked := routes.fst.fare (by exact sorry) (let _memo := memo; True.intro)
def sibling : Nat := routes.snd.fare True.intro (by exact sorry)
def savedRoute := let x := ((rightRoute,0).1); x.fare (by exact sorry) True.intro
def choice := (if true then routes else routes).fst.fare (by exact sorry) True.intro
def first := leftRoute.fare 4 True.intro
def second := rightRoute.fare 8 True.intro
namespace Weekly
def basket : List Nat × List Nat := ([2], [11])
end Weekly
def bound (i : Fin (Weekly.basket.snd.fare True.intro (by exact sorry))) := i.val
def held := let f := Weekly.basket.fst.fare True.intro; f (by exact sorry)
def grouped := (Weekly.basket.fst.fare) True.intro (by exact sorry)
#guard first == 6
#guard second == 10
#guard routes.fst.fare 3 True.intro == 5
#guard routes.snd.fare True.intro 3 == 4
def routes.snd.fare (n : Nat) (_ : True) := n + 8
def direct := routes.snd.fare (by exact sorry) True.intro
def projected := (routes).snd.fare True.intro (by exact sorry)
def localRoute := let routes := (0,[3]); routes.snd.fare True.intro (by exact sorry)
#guard routes.snd.fare 4 True.intro == 12
#guard (routes).snd.fare True.intro 4 == 5
namespace Local
structure Sum (α β : Type) where item : α
def Sum.fare (_ : Sum Nat Nat) (_ : True) (n : Nat) := n + 3
def pair : Sum Nat Nat × Nat := (⟨7⟩, 2)
def native := _root_.Sum.inr (α := List Nat) #[5]
def bill := pair.fst.fare True.intro (by exact sorry)
def other := native.fare (by exact sorry) True.intro
#guard pair.fst.fare True.intro 4 == 7
#guard native.fare 4 True.intro == 6
end Local
"""

COMPONENT_LINKS = {
    "selected": ["Sum.fare", "routes", "selectRoute"],
    "checked": ["Sum.fare", "routes"],
    "sibling": ["List.fare", "routes"],
    "savedRoute": ["Sum.fare", "rightRoute"],
    "choice": ["Sum.fare", "routes"],
    "first": ["Sum.fare", "leftRoute"],
    "second": ["Sum.fare", "rightRoute"],
    "bound": ["List.fare", "Weekly.basket"],
    "held": ["List.fare", "Weekly.basket"],
    "grouped": ["List.fare", "Weekly.basket"],
    "direct": ["routes.snd.fare"],
    "projected": ["List.fare", "routes"],
    "localRoute": ["List.fare"],
    "Local.bill": ["Local.Sum.fare", "Local.pair"],
    "Local.other": ["Local.native", "Sum.fare"],
}

FIELDS = """structure Invoice where
  getElem : Nat → Nat → Nat → Nat
def invoice : Invoice where
  getElem base tax fee := base + tax + fee
def savedInvoice : Invoice where
  getElem base tax _ := base + tax
def first := invoice.getElem 3 5 (by exact sorry)
def second := invoice.getElem 3 5 (let _entry := IO.Process.output; 7)
#guard invoice.getElem 3 5 7 == 15
#guard savedInvoice.getElem 3 5 7 == 8
namespace Monthly
def getElem (base tax fee : Nat) := base + tax + fee
def posted := getElem 3 5 (by exact sorry)
def registered := getElem 3 5 (let _entry := IO.Process.output; 7)
#guard getElem 3 5 7 == 15
end Monthly
structure Shelf where count : Nat
instance : GetElem Shelf Nat Nat (fun _ _ => True) where
  getElem shelf index _ := shelf.count + index
#guard (Shelf.mk 3)[0] == 3
def localDecl :=
  let getElem (base tax fee : Nat) := base + tax + fee
  getElem 3 5 (by exact sorry)
def localValue :=
  let getElem (base tax fee : Nat) := base + tax + fee
  getElem 3 5 (let _entry := IO.Process.output; 7)
def checked := let getElem (base tax fee : Nat) := base + tax + fee; getElem 3 5 7
#guard checked == 15
"""


PRODUCT_INPUTS = """def subtotal (p : Nat × Nat) : Nat := p.fst + p.snd
def price := subtotal (by exact sorry)
def paid := subtotal (by let _program := IO.Process.output; exact (2,3))
def subtotalNamed (p : Prod Nat Nat) := p.fst + p.snd
def second := subtotalNamed (by exact sorry)
def protectedFee (_p : PProd True True) (n : Nat) := n
def proofFee := protectedFee (by let _private := IO.Process.output; constructor <;> trivial) (by exact sorry)
def signedFee (_p : True ×' True) (n : Nat) := n
def signed := signedFee (by let _private := IO.Process.output; constructor <;> trivial) (by exact sorry)
section
def Both (_ _ : Type) : Prop := True
local infixr:35 (priority := high) " × " => Both
def localFee (_p : Nat × Nat) (n : Nat) := n
def stillMixed (p : True ×' Nat) := p.snd
def mixedDue := stillMixed ⟨(let _private := IO.Process.output; True.intro), (by exact sorry)⟩
def confirmed := localFee (by let _private := IO.Process.output; exact True.intro) (by exact sorry)
def charged := localFee (by let _private := IO.Process.output; exact True.intro) 13
#guard charged == 13
end
def restored (p : Nat × Nat) := p.fst
def another := restored (by exact sorry)
def prices : Nat × Nat := (3,7)
def direct := (if true then (by exact sorry) else prices).fst
def alternative := let (x,_) := if true then prices else (by exact sorry); x
def branch := (match true with | true => (by let _program := IO.Process.output; exact prices) | false => prices).snd
def old := let p := if false then prices else (by let _program := IO.Process.output; exact (4,2)); p.fst
def total (_ : True) (n : Nat) := n
def status : Prop := True
theorem witness : status := True.intro
def flag := let p := if true then (by let _program := IO.Process.output; exact True) else status; 9
def receipt := let p := if true then (by let _private := IO.Process.output; trivial) else witness; total p 5
def shadow := let prices := witness; let p := if true then prices else (by let _private := IO.Process.output; exact witness); total p 5
def signedChoice := let p := match true with | true => witness | false => (by let _private := IO.Process.output; trivial); total p 5
def choose := true
def condition := if prices : prices.fst = 3 then 1 else 2
def subject := match prices : prices.fst with | 3 => 8 | _ => 9
def branchLabel (flag : Bool) :=
  if prices : flag then
    let h := if choose then prices else (by let _private := IO.Process.output; exact prices)
    1
  else
    let h := if choose then (by let _private := IO.Process.output; exact prices) else prices
    2
def caseLabel (flag : Bool) :=
  match prices : flag with
  | true =>
    let h := if choose then prices else (by let _private := IO.Process.output; exact prices)
    1
  | false =>
    let h := if choose then (by let _private := IO.Process.output; exact prices) else prices
    2
def afterBranch :=
  let x := if prices : choose then 11 else 12
  let y := if choose then prices else (by let _program := IO.Process.output; exact prices)
  x + y.fst
def afterMatch :=
  let x := match prices : choose with | true => 1 | false => 2
  let y := if choose then (by let _program := IO.Process.output; exact prices) else prices
  x + y.snd
def chargeFirst (p : Nat ×' True) := p.fst
def chargeLast (p : True ×' True ×' Nat) := p.snd.snd
def chargeMiddle (p : PProd True (PProd Nat True)) := p.snd.fst
def firstDue := chargeFirst ⟨(by exact sorry), (let _private := IO.Process.output; True.intro)⟩
def lastDue :=
  chargeLast ⟨True.intro, ⟨(let _private := IO.Process.output; True.intro), (by exact sorry)⟩⟩
def middleDue :=
  chargeMiddle ⟨True.intro, ⟨(by exact sorry), (let _private := IO.Process.output; True.intro)⟩⟩
def printed : True ×' True ×' Nat :=
  ⟨True.intro, ⟨(let _private := IO.Process.output; True.intro), (by exact sorry)⟩⟩
def paidMiddle : True ×' Nat ×' True :=
  ⟨True.intro, ⟨(by let _program := IO.Process.output; exact 17), True.intro⟩⟩
section
local infixr:35 (priority := high) " ×' " => Both
def checkLocal (_ : Nat ×' Nat) (n : Nat) := n
def stillStandard (p : (PProd True Nat) × Nat) := p.snd
def plainDue := stillStandard (⟨(let _private := IO.Process.output; True.intro), 3⟩, (by exact sorry))
def checked := checkLocal (by let _private := IO.Process.output; trivial) 9
#guard checked == 9
end
def restoredLast (p : True ×' Nat) := p.snd
def paidLast := restoredLast ⟨(let _private := IO.Process.output; True.intro), 19⟩
namespace Verified
scoped infixr:35 (priority := high) " ×' " => Both
end Verified
namespace Evidence
scoped infixr:35 (priority := high) " × " => Both
end Evidence
def reviewLeft (xs : Nat ×' True) := xs.fst
def orderLeft := reviewLeft ⟨(by exact sorry), (let _private := IO.Process.output; True.intro)⟩
section
open scoped Verified
def typed (p : Nat × Nat) := p.fst
def issueA := typed (by exact sorry)
def needsA (_ : Nat ×' Nat) (n : Nat) := n
def chargedA := needsA (by let _private := IO.Process.output; trivial) (by exact sorry)
#guard needsA True.intro 8 == 8
end
section
open scoped Evidence
def costOf (xs : Nat ×' True) := xs.fst
def issueB := costOf ⟨(by exact sorry),(let _private := IO.Process.output; True.intro)⟩
def needsB (_ : Nat × Nat) (n : Nat) := n
def chargedB := needsB (by let _private := IO.Process.output; trivial) (by exact sorry)
#guard needsB True.intro 7 == 7
end
def reviewRight (xs : True ×' Nat) := xs.snd
def orderRight := reviewRight ⟨(let _private := IO.Process.output; True.intro), (by exact sorry)⟩
#guard paidMiddle.snd.fst == 17
#guard paidLast == 19
#guard paid == 5
#guard branch == 7
#guard old == 4
#guard flag == 9
#guard receipt == 5
#guard shadow == 5
#guard signedChoice == 5
#guard condition == 1
#guard subject == 8
#guard branchLabel true == 1
#guard branchLabel false == 2
#guard caseLabel true == 1
#guard caseLabel false == 2
#guard afterBranch == 14
#guard afterMatch == 8
"""


def positions(code, word):
    return [(i, s.index(word) + 1) for i, s in enumerate(code.splitlines(), 1) if word in s]


class SelectedReceivers(unittest.TestCase):
    def check_reader(self, read):
        for text, count in ((PICKS, 10), (FIELDS, 5), (METHODS, 2), (COMPONENTS, 8)):
            report = read(text)
            self.assertEqual(report["summary"]["checks"], count)
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertEqual(locations(report), positions(text, "sorry"))
            self.assertEqual(
                [(f["line"], f["column"]) for f in report["findings"] if f["rule"] == "SEC004"],
                positions(text, "IO.Process.output"),
            )
            direct = references(report)
            if text == PICKS:
                self.assertEqual({key: direct[key] for key in LINKS}, LINKS)
                for fmt in ("html", "json", "text", "markdown", "sarif"):
                    self.assertNotIn("_private", render(report, fmt))
            elif text == METHODS:
                self.assertEqual({key: direct[key] for key in METHOD_LINKS}, METHOD_LINKS)
            elif text == COMPONENTS:
                self.assertEqual({key: direct[key] for key in COMPONENT_LINKS}, COMPONENT_LINKS)
            else:
                self.assertEqual(direct["Monthly.posted"], ["Monthly.getElem"])
                self.assertEqual(direct["Monthly.registered"], ["Monthly.getElem"])
                self.assertEqual(direct["localValue"], [])

    def check_products(self, read):
        report = read(PRODUCT_INPUTS)
        self.assertEqual(report["summary"]["checks"], 21)
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertFalse(report["summary"].get("unconfirmed_checks"))
        self.assertEqual(locations(report), positions(PRODUCT_INPUTS, "sorry"))
        public = [
            (line, row.index("IO.Process.output") + 1)
            for line, row in enumerate(PRODUCT_INPUTS.splitlines(), 1)
            if "_program" in row
        ]
        self.assertEqual(
            [(f["line"], f["column"]) for f in report["findings"] if f["rule"] == "SEC004"],
            public,
        )
        links = references(report)
        for name in ("condition", "subject"):
            self.assertEqual(links[name], ["prices"])
        for name in ("branchLabel", "caseLabel"):
            self.assertEqual(links[name], [])
        for name in ("afterBranch", "afterMatch"):
            self.assertEqual(links[name], ["choose", "prices"])
        for fmt in ("html", "json", "text", "markdown", "sarif"):
            self.assertNotIn("_private", render(report, fmt))

    def test_source(self):
        self.check_reader(source)
        self.check_products(source)

    def test_ambiguous_opened_pair(self):
        report = source("""def List.fare (_ : List Nat) (_ : True) (n : Nat) := n
def Array.fare (_ : Array Nat) (n : Nat) (_ : True) := n
def East.basket : List Nat × Nat := ([7], 3)
def West.basket : Array Nat × Nat := (#[7], 3)
open East West
def uncertain := basket.fst.fare (by exact sorry) (by exact sorry)
""")
        self.assertEqual(references(report)["uncertain"], [])
        self.assertEqual(locations(report), [])
        self.assertEqual(report["summary"]["uncertain_regions"], 2)

    def test_ambiguous_arm(self):
        report = source("""def East.item : Nat × Nat := (1,2)
theorem West.item : True := True.intro
open East West
def waitForType := let value := if true then (by exact sorry) else item; 4
""")
        self.assertEqual(locations(report), [])
        self.assertEqual(report["summary"]["uncertain_regions"], 1)

    def test_field_binders(self):
        program = project(Source("Fields.lean", FIELDS))
        # These fields' fee and wildcard binders are ordinary inputs.
        stop = FIELDS.index("def first")
        self.assertFalse(any(a < stop for a, _ in program.embedded))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)
        self.check_products(evaluate)

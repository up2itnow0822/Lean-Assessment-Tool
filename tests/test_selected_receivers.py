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

    def test_source(self):
        self.check_reader(source)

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

    def test_field_binders(self):
        program = project(Source("Fields.lean", FIELDS))
        # These fields' fee and wildcard binders are ordinary inputs.
        stop = FIELDS.index("def first")
        self.assertFalse(any(a < stop for a, _ in program.embedded))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.check_reader(evaluate)

"""Expected inputs follow their owner through wrappers, fields and shadowing."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_record_inputs import (
    HEADER,
    OK,
    PROOF,
    SENSITIVE_PROOF,
    SENSITIVE_VALUE,
    VALUE,
    examples,
)
from tests.test_signature_order import locations, references

START = (
    HEADER
    + """def weight (b : Option Batch) := (b.map Batch.size).getD 0
def fromReceipt (p : Accepted) : Option Batch := some ⟨p.count, p.valid⟩
def via (f : Nat → Batch) := (f 0).size
structure Shelf where
  batches : List (Option Batch)
structure Container where
  pair : Unit × Batch
structure Seal where
  approval : Subtype (fun _ : True => True)
  weight : Nat
structure Tray where
  samples : Vector Batch 1
"""
)


def wrapped():
    for expr in (
        "some T",
        ".some T",
        "Option.some T",
        "_root_.Option.some T",
        "some (val := T)",
        "pure T",
        "do return T",
        "some <| T",
        "some (if true then T else acquire 0)",
        "some (by exact T)",
        "some (let n := V; ⟨n, P⟩)",
        "some (match acquire 2 with | _ => T)",
        "some { size := V, ready := P }",
        "some (id T)",
    ):
        yield expr, "Option Batch", ".map Batch.size |>.getD 0"
        yield "weight (" + expr + ")", "Nat", ""
    for expr in ("issue <| T", "T |> issue", "id (issue T)", "by exact issue T"):
        yield expr, "Accepted", ".count"
    yield "(fun b : Batch => b.size) T", "Nat", ""
    yield "via (fun _ => T)", "Nat", ""
    yield "sizes [if true then T else acquire 0]", "Nat", ""
    yield "sizes [id T]", "Nat", ""
    for expr in ("⟨[some T]⟩", "{ batches := [.some T] }", ".mk [some T]", "Shelf.mk [some T]"):
        yield expr, "Shelf", ".batches.map weight |>.sum"
    yield "⟨((), T)⟩", "Container", ".pair.2.size"
    yield "((), T, ())", "Unit × Batch × Unit", ".2.1.size"
    yield "((), (), T)", "Unit × Unit × Batch", ".2.2.size"
    yield "((), (), T)", "Prod Unit (Prod Unit Batch)", ".2.2.size"
    yield "(T, ())", "Prod Batch Unit", ".1.size"
    yield "[((), (), T)]", "List (Unit × Unit × Batch)", ".map (fun p => p.2.2.size) |>.sum"
    yield "{pair := ((), T)}", "Container", ".pair.2.size"
    yield "⟨#v[T]⟩", "Tray", ".samples.toList.map amount |>.sum"
    yield "⟨⟨P, P⟩, V⟩", "Seal", ".weight"
    yield "{approval := ⟨P, P⟩, weight := V}", "Seal", ".weight"
    for f in (
        "some := fromReceipt",
        "some : Accepted → Option Batch := fromReceipt",
        "some := fun (p : Accepted) => fromReceipt p",
    ):
        yield "let " + f + "; some ⟨P, V⟩", "Option Batch", ".map Batch.size |>.getD 0"


STOCK = (
    START
    + """abbrev Inventory := List Batch
abbrev Pending := Option Batch
abbrev Stock := Batch
def spare : Batch := acquire 0
def crates : List Batch := []
def waiting : Option Batch := none
def emptyShelf : Array Batch := #[]
def copyAt (f : Nat → Nat → Batch) := f 0 1
structure Plan where
  select (i : Nat) : Batch
structure Office where
  dispatch : Nat → Option Batch
"""
)


def through_collections():
    # Each repaired result must contain the exact number written in the program.
    # In particular every fallback is exercised at runtime by a guard.
    total = ".map amount |>.sum"
    optional = ".map amount |>.getD 0"
    for expr in (
        "T :: crates",
        "spare :: T :: []",
        "T :: [spare]",
        "[T] ++ crates",
        "[spare] ++ [T]",
        ".cons T []",
        "List.cons spare [T]",
        "List.singleton T",
        "List.append [T] []",
        "List.replicate 1 T",
        "[spare].set 0 T",
        "List.set [spare] 0 T",
        "[T,spare].reverse",
        "(T :: crates).reverse",
        "[T].filter fun _ => true",
        "List.map (fun _ => T) [0]",
        "[0].map (fun _ => T)",
        "[0] |>.map (fun _ => T)",
        "[spare].map fun _ => T",
        "if true then T :: crates else []",
        "let b : Batch := T; [b]",
    ):
        yield expr, "List Batch", total
    for expr in (
        "@some Batch T",
        "Option.some (α := Batch) T",
        ".some (val := T)",
        "T |> some",
        "Option.guard (fun _ => true) T",
        "do pure T",
        "do let x : Batch := T; return x",
        "do if true then return T else return spare",
        "Option.map (fun _ => T) (some 0)",
        "(some 1).map (fun _ => T)",
        "let some := fromReceipt; .some T",
        "let pure := fromReceipt; pure ⟨P, V⟩",
    ):
        yield expr, "Option Batch", optional
    for expr in (
        "emptyShelf.push T",
        "Array.push emptyShelf T",
        "#[spare].set 0 T (by decide)",
        "#[0].map (fun _ => T)",
    ):
        yield expr, "Array Batch", ".toList" + total
    for expr in (
        "crates.headD T",
        "crates.getLastD T",
        "crates.getD 0 T",
        "waiting.getD T",
        "emptyShelf.getD 0 T",
        "List.headD crates T",
        "Option.getD waiting T",
        "copyAt (fun _ _ => T)",
        "id (α := Batch) T",
    ):
        yield expr, "Batch", ".size"
    yield from inferred_collections(total, optional)
    yield from other_containers(total, optional)


def inferred_collections(total, optional):
    # No written result type. Infer the input from the receiver or a supplied type.
    for expr in (
        "crates.headD T",
        "crates.reverse.headD T",
        "emptyShelf.toList.headD T",
        "crates.headD (fallback := T)",
        "List.headD (as := crates) (fallback := T)",
        "crates.headD (by exact T)",
        "Option.getD (α := Batch) none T",
        "(none : Option Batch).getD T",
        "let typed := crates; typed.headD T",
        "let pending : Option Batch := none; pending.getD T",
        "(crates.map id).headD T",
        "(crates.map (fun x => x)).headD T",
        "(crates.map (β := Batch) id).headD T",
        "id (α := Batch) T",
    ):
        yield expr, "", ".size"
    for expr in (
        "crates.headD T |>.size",
        "(waiting |>.getD T).size",
        "let b := waiting.getD T; b.size",
    ):
        yield expr, "", ""
    for expr in ("emptyShelf.push T", "@Array.push Batch emptyShelf T"):
        yield expr, "", ".toList" + total
    for expr in (
        "[T] ++ crates",
        "spare :: [T]",
        "List.cons T crates",
        "List.map (β := Batch) (fun _ => T) [0]",
    ):
        yield expr, "", total
    yield "some (α := Batch) T", "", optional


def other_containers(total, optional):
    yield "[T]", "Inventory", total
    yield "pure T", "Pending", optional
    yield "[T]", "List Stock", total
    yield "[.some T, none]", "List (Option Batch)", ".map weight |>.sum"
    yield "some [T]", "Option (List Batch)", ".map sizes |>.getD 0"
    yield "⟨(), T, ()⟩", "Unit × Batch × Unit", ".2.1.size"
    yield "⟨(), (), T⟩", "Unit × Unit × Batch", ".2.2.size"
    yield ".mk () T", "Prod Unit Batch", ".2.size"
    yield "⟨fun _ => T⟩", "Plan", ".select 0 |>.size"
    yield "{ select _ := T }", "Plan", ".select 0 |>.size"
    yield "{ dispatch _ := some T }", "Office", ".dispatch 0 |> weight"
    yield "[fun _ => T]", "List (Nat → Batch)", ".map (fun f => (f 0).size) |>.sum"


MORE = (
    STOCK
    + """def confirmed : List Accepted := []
def confirm (a : Accepted) : Batch := ⟨a.count, a.valid⟩
def lookupAt (n : Nat) : List Batch := List.replicate n spare
def outgoing : Inventory := crates
def bin : Option (List Batch) := some crates
def lists : List (List Batch) := [crates]
"""
)


def inferred_fallbacks():
    # Each collection is empty. None of the repairs can pass by taking a
    # value already in the collection instead of evaluating the fallback.
    for table in (
        "crates.map (fun x => id x)",
        "crates.map (fun | x => x)",
        "crates.map (fun _ => spare)",
        "confirmed.map confirm",
        "confirmed.map (fun a => confirm a)",
        "confirmed.filterMap fun a => some (confirm a)",
        "if true then crates else []",
        "let xs := crates; xs",
        "lists.head!",
        "crates ++ []",
        "bin.getD []",
        "lookupAt 0",
        "outgoing",
    ):
        yield f"({table}).headD T", "", ".size"
    for expr in (
        "let xs := lookupAt 0; xs.headD T",
        "let ys := crates.map id; ys.getLastD T",
        "crates[0]?.getD T",
        "emptyShelf[3]?.getD T",
        "waiting.getD (by exact T)",
    ):
        yield expr, "", ".size"
    for table in (
        "crates.map issue",
        "crates.map (fun x => issue x)",
        "crates.map (β := Accepted) issue",
    ):
        yield f"({table}).headD ⟨P, V⟩", "", ".count"


def projected_records():
    yield from inferred_fallbacks()
    for term in (
        "[T][0]",
        "[T][0]!",
        "#[T][0]",
        "#v[T][0]",
        "let b := T; b",
        "(fun _ : Unit => T) ()",
    ):
        yield term, "Batch", ".size"
    for term in (
        "[T].map id",
        "[T].map (fun x => x)",
        "[T].map (fun | x => x)",
        "#[T].toList",
        "List.map id [T]",
        "(fun _ => T) <$> [1]",
        "let xs := [T]; xs",
        "(fun _ : Unit => [T]) ()",
    ):
        yield term, "List Batch", ".map amount |>.sum"
    for term in (
        "some T <|> none",
        "none <|> some T",
        "some () >>= fun _ => some T",
        "do let _ ← some true; return T",
        "(fun _ => T) <$> some ()",
        "[T][0]?",
        "some T |>.map id",
    ):
        yield term, "Option Batch", ".map amount |>.getD 0"
    yield "[T].zip [true]", "List (Batch × Bool)", ".map (fun x => x.1.size) |>.sum"
    yield "[0].zip [T]", "List (Nat × Batch)", ".map (fun x => x.2.size) |>.sum"
    yield "[T].toArray", "Array Batch", ".toList.map amount |>.sum"


def defaults(value, proof, checks=False):
    return examples(value, proof, checks, header=MORE, cases=projected_records)


def parcels(value, proof, checks=False):
    return examples(value, proof, checks, header=STOCK, cases=through_collections)


def inputs(value, proof, checks=False):
    return examples(value, proof, checks, header=START, cases=wrapped)


class NestedRecords(unittest.TestCase):
    def check_reader(self, read, generate):
        draft, expected = generate(VALUE, PROOF)
        dirty = read(draft)
        self.assertEqual(locations(dirty), expected)
        self.assertFalse(gate(dirty, fail_on="error")["passed"])
        clean = read(generate("6", OK, True)[0], baseline=dirty)
        self.assertEqual(clean["summary"]["checks"], len(expected))
        self.assertTrue(gate(clean, fail_on="error")["passed"])
        self.assertEqual(
            len([f for f in clean["comparison"]["resolved_findings"] if f["rule"] == "COR001"]),
            len(expected),
        )
        private = read(generate("6", SENSITIVE_PROOF, True)[0])
        self.assertEqual(private["score"]["dimensions"], clean["score"]["dimensions"])
        self.assertEqual(private["summary"]["checks"], len(expected))
        for report in (dirty, private):
            self.assertEqual(report["summary"]["uncertain_regions"], 0)
            self.assertFalse(any("accountID" in refs for refs in references(report).values()))
            for fmt in ("text", "markdown", "json", "html", "sarif"):
                self.assertNotIn("_privateEntry", render(report, fmt))
        data, expected = generate(SENSITIVE_VALUE, OK, True)
        public = read(data)
        found = [(f["line"], f["column"]) for f in public["findings"] if f["rule"] == "SEC004"]
        self.assertEqual(found, expected)
        self.assertEqual(locations(public), [])
        self.assertFalse(gate(public, thresholds={"security": 100})["passed"])

    def test_source(self):
        self.check_reader(source, inputs)

    def test_collection_operands(self):
        self.check_reader(source, parcels)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_compiler(self):
        self.check_reader(evaluate, inputs)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_collection_compiler(self):
        self.check_reader(evaluate, parcels)

    def test_projected_records(self):
        self.check_reader(source, defaults)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_projected_compiler(self):
        self.check_reader(evaluate, defaults)

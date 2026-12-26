"""Bounded values, proof-only tactics and adjacent program alternatives."""

from __future__ import annotations

import re
import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate
from .test_collection_calls import source
from .test_record_binders import DEFINITIONS, expected_sites, verify_examples
from .test_signature_order import locations, references

NESTED = """/-- Two values with independent bounds. -/
def limits (b : Bool) : {d : {x : Nat // x ≤ 8} × {y : Nat // y ≤ 9} // d.1.val ≤ d.2.val} :=
  if b then
    ⟨⟨⟨1, sorry⟩, ⟨2, sorry⟩⟩, sorry⟩
  else by
    have ok : 3 ≤ 4 := by sorry
    refine ⟨⟨⟨3, sorry⟩, ⟨4, ?_⟩⟩, ok⟩
    exact sorry
/-- Preserve an unfinished value inside both checks. -/
def unfinished : {d : {x : Nat // x ≤ 8} × {y : Nat // y ≤ 9} // d.1.val ≤ d.2.val} :=
  ⟨⟨⟨sorry, sorry⟩, ⟨2, sorry⟩⟩, sorry⟩
#guard (limits true).val.1.val == 1
#guard (limits false).val.2.val == 4
"""

GOALS = """/-- Branch-local proof work follows two initialized bindings. -/
def proofWork (b : Bool) : {d : {x : Nat // x ≤ 8} × {y : Nat // y ≤ 9} // d.1.val ≤ d.2.val} :=
  if b then
    ⟨⟨⟨1, sorry⟩, ⟨2, sorry⟩⟩, sorry⟩
  else by
    let a : Nat := 3
    have ok : a ≤ 4 := by sorry
    refine ⟨⟨⟨a, sorry⟩, ⟨4, ?_⟩⟩, ok⟩
    apply Nat.le_trans (Nat.le_refl _)
    have known : 4 ≤ 9 := by decide
    exact sorry

/-- Keep a data argument to a function, even when its result contains two checks. -/
def adapt (data : (Nat × Nat) × (Nat × Nat)) : Fin 8 × Fin 9 :=
  (⟨data.1.1 % 8, Nat.mod_lt _ (by decide)⟩, ⟨data.2.1 % 9, Nat.mod_lt _ (by decide)⟩)

/-- Both pairs inside the argument contain plain data. -/
def feed (b : Bool) : Fin 8 × Fin 9 :=
  adapt (if b then ((1, sorry), (2, sorry)) else ((1, 2), (2, 3)))

/-- The anonymous constructor notation here also introduces a pair of data. -/
def more (b : Bool) : Fin 8 × Fin 9 :=
  adapt (if b then ⟨⟨1, sorry⟩, ⟨2, sorry⟩⟩ else ⟨⟨1, 2⟩, ⟨2, 3⟩⟩)

/-- An earlier tactic has opened two independent goals. -/
def different : Fin 8 × Nat := by
  constructor
  refine ⟨2, ?_⟩
  exact sorry
  exact sorry
#guard (proofWork true).val.1.val == 1
#guard (proofWork false).val.2.val == 4
"""

INLINE = """/-- A proof for the first branch precedes a separate data hole. -/
def rightValue (b : Bool) : Fin 8 :=
  if b then by refine ⟨1, ?_⟩; exact sorry else ⟨sorry, by sorry⟩

/-- Only the bound is missing for the first branch. -/
def boundOnly (b : Bool) : Fin 8 :=
  if b then by refine ⟨1, ?_⟩; exact sorry else ⟨3, by decide⟩
#guard (boundOnly true).val == 1
#guard (boundOnly false).val == 3
"""

ARMS = """/-- A one-line match selects one of two bounded values. -/
def region (b : Bool) : Fin 8 :=
  match b with | true => by refine ⟨1, ?_⟩; exact sorry | false => ⟨sorry, sorry⟩

/-- An inner conditional belongs to the proof term. -/
def folded (b c : Bool) : Fin 8 :=
  if b then by refine ⟨1, ?_⟩; exact if c then sorry else sorry else ⟨sorry, sorry⟩
/-- Keep the incoming function distinct from the pair it returns. -/
def windows : Bool → Fin 8 × Fin 9 :=
  fun b ↦ if b then ⟨⟨sorry, sorry⟩, ⟨2, sorry⟩⟩ else (⟨3, sorry⟩, ⟨sorry, sorry⟩)
"""

EQUATIONS = """/-- Select the first page from a small set. -/
def page : Bool → Fin 7
  | true => by
    let n : Nat := 1
    refine ⟨n, ?_⟩
    match n with
    | 1 => exact sorry
    | _ => exact sorry
  | false => by sorry

/-- A proof-only argument precedes a missing number. -/
def routed : Bool → Fin 7
  | true => by refine ⟨0, ?_⟩; exact sorry
  | false => ⟨sorry, sorry⟩
"""

# Coordinates come from the expressions above. Each of the other placeholders
# supplies a proof. Keep the program targets as an explicit independent key.
SAMPLES = [
    (NESTED, [(11, 6)]),
    (GOALS, [(19, 25), (19, 37), (23, 25), (23, 37), (30, 9)]),
    (INLINE, [(3, 50)]),
    (EQUATIONS, [(9, 17), (14, 15)]),
    (ARMS, [(3, 69), (7, 71), (10, 23), (10, 69)]),
]

CHECKS = """#guard unfinished.val.1.val == 1
#guard (feed true).1.val == 1
#guard (more false).2.val == 2
#guard different.2 == 1
#guard (rightValue false).val == 1
#guard (region false).val == 1
#guard (folded false true).val == 1
#guard (windows true).1.val == 1
#guard (windows false).2.val == 1
#guard (page true).val == 1
#guard (page false).val == 1
#guard (routed false).val == 1
"""


def assembled():
    text = ""
    sites = []
    for sample, key in SAMPLES:
        first = text.count("\n")
        sites.extend((first + line, column) for line, column in key)
        text += sample + "\n"
    return text, sites


def finish(text, sites):
    lines = text.splitlines(keepends=True)
    for row, column in reversed(sites):
        line, i = lines[row - 1], column - 1
        if line[i : i + 5] != "sorry":
            raise ValueError("Stale control position")
        answer = "exact ⟨1, by decide⟩" if line[:i].endswith("by ") else "1"
        lines[row - 1] = line[:i] + answer + line[i + 5 :]
    result = "".join(lines).replace("by sorry", "by decide")
    return result.replace("sorry", "(by decide)") + CHECKS


def errors(report):
    return [
        (f["rule"], f["line"], f["column"]) for f in report["findings"] if f["severity"] == "error"
    ]


CUSTOM = """structure Trip.Pass where
  zone : Nat
structure Code (_a _b : Type) where
  price : Nat
def Sum.price (_ : Sum Trip.Pass Nat) := 5
def stdPass : Trip.Pass ⊕ Nat := Sum.inr 7
def usual := stdPass.price
#guard usual == 5
section
local infixr:30 (priority := high) " ⊕ " => Code
def special : Trip.Pass ⊕ Nat := ⟨9⟩
def checkout := special.price
#guard checkout == 9
end
"""

PAIRS = """def invoiceID := 29
def received : PProd Nat True := by
  constructor
  · exact FEE
  · exact SIGN
def labelled : _root_.PProd True Nat := by
  constructor
  · exact SIGN
  · exact FEE
def other : PProd True Nat := PProd.mk SIGN FEE
def checkedFee (p : PProd Nat True) := p.fst
def selected := checkedFee ⟨FEE, SIGN⟩
def collect := checkedFee (PProd.mk FEE SIGN)
namespace Office
structure PProd (_a _b : Sort _) where
  left : Nat
  right : Nat
def costs : PProd Nat True := ⟨FEE, FEE⟩
end Office
"""


class PairFields(unittest.TestCase):
    def check_products(self, read):
        typed = read(CUSTOM)
        self.assertEqual(errors(typed), [])
        self.assertEqual(typed["summary"]["checks"], 2)
        self.assertEqual(references(typed)["usual"], ["Sum.price", "stdPass"])
        self.assertEqual(references(typed)["checkout"], ["special"])

        fee = "(by exact sorry)"
        signed = "(let _privateEntry := invoiceID; sorry)"
        text = PAIRS.replace("FEE", fee).replace("SIGN", signed)
        expected = [
            (y, x + fee.index("sorry") + 1)
            for y, line in enumerate(text.splitlines(), 1)
            for x in range(len(line))
            if line.startswith(fee, x)
        ]
        self.assertEqual(len(expected), 7)
        original = read(text)
        self.assertEqual(locations(original), expected)
        self.assertEqual(original["summary"]["uncertain_regions"], 0)
        self.assertFalse(any("invoiceID" in row for row in references(original).values()))
        safe = read(text.replace(signed, "True.intro"), baseline=original)
        self.assertEqual(original["score"], safe["score"])
        self.assertEqual(references(original), references(safe))

    def check(self, read):
        self.check_products(read)
        text, key = assembled()
        expected = [("COR001", a, b) for a, b in key]
        original = read(text)
        self.assertEqual(errors(original), expected)
        self.assertEqual(original["files"][0]["uncertain_regions"], 0)
        self.assertEqual(original["summary"]["checks"], 6)
        # Replace an entire chain of tactics and finish one bound inline.
        start = text.index("    apply Nat.le_trans")
        end = text.index("\n\n", start)
        proof = text[:start] + "    decide" + text[end:]
        proof = proof.replace("exact sorry else", "decide else")
        compared = read(proof, baseline=original)
        self.assertEqual(compared["score"], original["score"])
        self.assertEqual(compared["comparison"]["new"], 0)
        self.assertEqual(compared["comparison"]["resolved"], 0)
        self.assertEqual(len(errors(compared)), len(key))
        completed = read(finish(text, key), baseline=original)
        self.assertEqual(errors(completed), [])
        self.assertEqual(completed["summary"]["checks"], 18)
        cleared = completed["comparison"]["resolved_findings"]
        self.assertEqual(sum(f["rule"] == "COR001" for f in cleared), len(key))

    def test_source(self):
        self.check(lambda text, baseline=None: assess({"Readings.lean": text}, baseline=baseline))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_lean(self):
        self.check(evaluate)


def beginnings(typ, seed, empty):
    """The type of the accumulator can be visible on either side of the separator."""
    yield f": {typ} := {empty}"
    yield f":= {empty}"
    yield f":= ({empty} : {typ})"
    yield f":= (⟨{seed}⟩ : {typ})"
    yield f":= {typ}.mk {seed.replace(', ', ' ')}"
    yield f":= id {empty}"
    yield f":= if true then {empty} else {empty}"
    yield f": {typ} ← pure {empty}"
    yield f"← pure {empty}"
    yield f"<- pure ({empty} : {typ})"


def updates(record):
    yield f"entry := {record}"
    yield f"for _ in [0] do\n    entry := {record}"
    yield f"for _ in [1] do {{ entry := {record} }}"
    yield f"if true then do {{ entry := {record} }}"
    arg = f"({record})" if record.startswith(".") else record
    yield f"entry ← pure {arg}"
    yield f"for _ in [0] do\n    entry <- pure ({record})"
    yield f"entry ← pure <| {record}"
    yield f"match true with\n  | true => entry := id {arg}\n  | false => pure ()"


def selected_values():
    """The fallback's pair can contain records in either field, including both."""
    for first, second, visible in (
        ("x, 42", "emptyBill, 42", "fst.amount"),
        ("42, x", "42, emptyBill", "snd.amount"),
        ("x, y", "emptyBill, emptyReceipt", "1.amount"),
        ("y, x", "emptyReceipt, emptyBill", "1.count"),
        ("y, x", "emptyReceipt, emptyBill", "2.amount"),
        ("0, (x, y)", "0, (emptyBill, emptyReceipt)", "2.2.count"),
    ):
        data = "let x := ⟨V, P⟩; "
        if "y" in first:
            data += "let y := ⟨P, V⟩; "
        for items, call, result in (
            ("some (A)", "item.getD (B)", 6),
            ("some (A)", "Option.getD item (B)", 6),
            ("[(A)]", "item.headD (B)", 6),
            ("#[(A)]", "item.getD 0 (B)", 6),
            ("[(A)]", "item[0]?.getD (B)", 6),
            ("[(A)]", "item[1]?.getD (B)", 0),
        ):
            entry = items.replace("A", first)
            selected = call.replace("B", second)
            yield f"{data}let item := {entry}; ({selected}).{visible}", result


def stored_updates(typ, field, empty, values):
    start = f"  let mut entry : {typ} := {empty}\n  "
    done = f"\n  return entry.{field}"
    record = f"⟨{values}⟩"
    for step in (
        f"entry := (← pure {record})",
        f"entry := (← pure ({record}))",
        f"entry := (← (pure {record}))",
        f"entry ← (do let x := {record}; pure x)",
        f"entry ← (do {{ let _n := 1; pure {record} }})",
        f"entry := (← (do {{ let _n := 1; pure {record} }}))",
        f"let replace := fun (_ : Nat) => {record}\n  entry := replace 0",
        f"let replace (_ : Nat) := {record}\n  entry := replace 0",
        f"let replace (_n : Nat) := {record}\n  entry := replace (_n := 0)",
        f"let replace (_ : Nat) : {typ} := {record}\n  entry := replace 0",
        f"let fresh := {record}\n  entry := fresh",
        f"let fresh := {record}\n  entry ← pure fresh",
    ):
        yield start + step + done


def scope_updates():
    """Shadowed pure can exchange field positions. Only its own parameter applies."""
    yield """  let mut entry := emptyBill
  let pure (x : Receipt) : Id Charge := ⟨x.count, x.valid⟩
  entry ← pure ⟨P, V⟩
  return entry.amount"""
    yield """  let mut entry := emptyReceipt
  let pure := fun (x : Charge) => (⟨x.signed, x.amount⟩ : Receipt)
  entry ← pure ⟨V, P⟩
  return entry.count"""
    yield """  let mut entry : Charge ← pure ⟨V, P⟩
  return entry.amount"""
    yield """  let mut entry : Receipt := (← pure ⟨P, V⟩)
  return entry.count"""
    yield """  let mut entry := (← pure emptyReceipt)
  entry := ⟨P, V⟩
  return entry.count"""
    yield """  let mut entry := emptyBill
  if true then entry := id ⟨V, P⟩ else entry := ⟨V, P⟩
  return entry.amount"""
    yield """  let mut entry := emptyBill
  for n in [0,1] do
    if n = 0 then
      entry := id ⟨V, P⟩
    else
      entry := ⟨V, P⟩
  return entry.amount"""
    yield """  let mut entry := emptyBill
  let build := fun (_ : Nat) => ⟨V, P⟩
  for _ in [0] do
    entry ← pure (build 3)
  return entry.amount"""
    yield """  let mut entry := emptyBill
  entry ← pure (if true then ⟨V, P⟩ else ⟨V, P⟩)
  return entry.amount"""
    yield """  let mut entry := emptyBill
  let x := ⟨V, P⟩
  entry := id x
  return entry.amount"""


def pair_updates():
    for seed, replacement, field in (
        ("(⟨1, True.intro⟩ : PProd Nat True)", "⟨V, P⟩", "fst"),
        ("(⟨True.intro, 1⟩ : PProd True Nat)", "⟨P, V⟩", "snd"),
        ("PProd.mk 1 True.intro", "⟨V, P⟩", "fst"),
        ("PProd.mk True.intro 1", "⟨P, V⟩", "snd"),
        ("(emptyBill, 0)", "(⟨V, P⟩, 1)", "1.amount"),
        ("(0, emptyReceipt)", "(0, ⟨P, V⟩)", "2.count"),
        ("[emptyReceipt]", "[⟨P, V⟩]", "headD emptyReceipt |>.count"),
        ("[emptyBill]", "[⟨V, P⟩]", "headD emptyBill |>.amount"),
        ("some emptyReceipt", "some ⟨P, V⟩", "getD emptyReceipt |>.count"),
        ("some emptyBill", "some ⟨V, P⟩", "getD emptyBill |>.amount"),
    ):
        yield f"  let mut entry := {seed}\n  entry := {replacement}\n  return entry.{field}"


def calculations():
    yield from scope_updates()
    yield from pair_updates()
    for typ, field, empty, seed, values in (
        ("Charge", "amount", "emptyBill", "0, True.intro", "V, P"),
        ("Receipt", "count", "emptyReceipt", "True.intro, 0", "P, V"),
    ):
        yield from stored_updates(typ, field, empty, values)
        for start in beginnings(typ, seed, empty):
            for update in updates(f"⟨{values}⟩"):
                yield f"  let mut entry {start}\n  {update}\n  return entry.{field}"
        for update in updates(f".mk {values.replace(', ', ' ')}"):
            yield f"  let mut entry := {empty}\n  {update}\n  return entry.{field}"
    yield """  let mut entry := emptyBill
  let packet : Manifest := { entry := ⟨P, V⟩ }
  let _ := chargeFor (entry := ⟨P, V⟩)
  entry := ⟨packet.entry.count, P⟩
  return entry.amount"""
    yield """  let entry := emptyBill
  let mut entry := entry
  if true then
    let mut receipt := emptyReceipt
    receipt := ⟨P, V⟩
    entry := ⟨receipt.count, P⟩
  return entry.amount"""


def mutable_examples(value, proof, checks):
    def fill(term):
        return re.sub(r"\b[VP]\b", lambda m: value if m[0] == "V" else proof, term)

    parts = [
        DEFINITIONS,
        "structure Manifest where\n  entry : Receipt",
        "def chargeFor (entry : Receipt) := entry.count",
    ]
    for i, term in enumerate(calculations()):
        body = fill(term)
        parts.append(f"def total{i} : Nat := Id.run do\n{body}")
        if checks:
            parts.append(f"#guard total{i} == 6")
    for i, (term, result) in enumerate(selected_values()):
        body = fill(term)
        parts.append(f"def selected{i} : Nat := {body}")
        if checks:
            parts.append(f"#guard selected{i} == {result}")
    text = "\n".join(parts) + "\n"
    return text, expected_sites(text.splitlines(), value), {}


class MutableFields(unittest.TestCase):
    def verify(self, read):
        verify_examples(
            self, read, mutable_examples, len(list(calculations())) + len(list(selected_values()))
        )

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

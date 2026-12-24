"""Delayed goal assignments can supply program values, proofs or both."""

from __future__ import annotations

import shutil
import unittest
from itertools import permutations, product

from lean_assess.engine import assess

from .test_assertions import evaluate

PACKET = """structure Packet where
  checked : True
  temp : Nat

"""

NAMED = (
    PACKET
    + """def direct : Packet := Packet.mk ?valid ?value
where finally
  case value => exact (by exact @data)
  case valid => exact @proof

def grouped : Packet := (by
  refine ⟨?p, ?d⟩
  case p => exact @proof
  case d => exact @data)

def reordered : Packet := { temp := ?_, checked := ?_ }
where finally
  · exact @proof
  · exact @data

def positional : Packet := by
  refine Packet.mk (temp := ?_) (checked := ?_)
  · exact @proof
  · exact @data

def nested : Packet := ⟨?p, helper⟩
where
  helper : Nat := ?n
finally
  · exact @data
  · exact @proof

def selected : Packet := by
  refine ⟨?proof, ?number⟩
  rotate_left
  · exact @data
  · exact @proof

def directInline : Packet := by refine ⟨?_, ?_⟩; exact @proof; exact @data
def together : Packet := by refine ⟨?_, ?_⟩ <;> exact @data
def shared : Packet := ⟨?_, ?_⟩
where finally all_goals exact @data

def deferred : Nat := ?count
where finally exact (by exact @data)

def byFocus : Packet := by
  refine ⟨?_, ?_⟩
  next => exact @proof
  next =>
    have e : True := trivial
    exact (by exact @data)
"""
)

CONTROL = """def cleanup (release : Nat → IO Unit) : IO (Fin 8) := do
  try
    return ⟨?count, ?valid⟩
  finally
    release @data
where finally
  case valid => exact @proof
  case count => exact @data

def withHelper (release : Nat → IO Unit) : IO (Fin 8) := do
  let n ← helper
  return ⟨n, ?valid⟩
where helper : IO Nat := do
  try
    return 1
  finally
    release @data
finally
  case valid => exact @proof

def inlineHelper (close : Nat → IO Unit) : IO (Fin 8) := do return ⟨1, ?ok⟩ where aux : IO Nat := do
  try
    return 1
  finally
    close @data
finally
  case ok => exact @proof

def groupedResult : Option (Fin 3 × Nat) :=
  some ⟨⟨1, by decide⟩, ?value⟩
where finally
  case value => exact @data

def byte : Option Char := some ⟨65, ?_⟩
where finally exact @proof

def text : String := String.ofByteArray ByteArray.empty ?ok
where finally
  case ok => exact @proof
"""

BRANCHES = """structure Result where
  reading : Nat × Nat
  valid : True

def field : Result := ⟨?samples, ?pf⟩
where finally
  case samples => exact ⟨0, @data⟩
  case pf => exact @proof

def localData : Result := by
  let values : Nat × Nat := by
    refine ⟨0, ?data⟩
    exact @data
  exact ⟨values, trivial⟩

def localProof : Nat := by
  let value : Fin 8 := by
    refine ⟨1, ?_⟩
    exact @proof
  exact value.val

def adjacent (b : Bool) : Fin 3 := by
  cases b
  refine ⟨1, ?_⟩
  exact @proof
  exact @data

def both (b : Bool) : Fin 8 := by
  cases b
  · refine ⟨1, ?_⟩
    exact @proof
  · refine ⟨?n, ?ok⟩
    case ok =>
      have h : ∀ k : Nat, k = k := by intro k; rfl
      exact @proof
    case n => exact @data
"""


def assignments(
    header: str, mask: tuple[bool, ...], order: tuple[int, ...] | None, refine: bool
) -> list[str]:
    indices = range(len(mask))
    values = ", ".join(f"?v{i}" if order else "?_" for i in indices)
    if refine:
        lines = [header + "by", f"  refine ⟨{values}⟩"]
    else:
        lines = [header + f"⟨{values}⟩", "where finally"]
    for index in order or indices:
        tag = f"case v{index} =>" if order else "·"
        value = "@proof" if mask[index] else "@data"
        lines.append(f"  {tag} exact {value}")
    return lines


def make_packets() -> str:
    """Give each field a type and rotate the order in which names are filled."""
    lines = []
    count = 0
    for width in (1, 2, 3):
        orders = (*permutations(range(width)), None)
        for mask in product((False, True), repeat=width):
            name = "Data" + "".join("P" if proof else "D" for proof in mask)
            lines.append(f"structure {name} where")
            for j, proof in enumerate(mask):
                lines.append(f"  slot{j} : " + ("True" if proof else "Nat"))
            for order, refine in product(orders, (False, True)):
                count += 1
                header = f"def usePacket{count} : {name} := "
                lines.extend(assignments(header, mask, order, refine))
    return "\n".join(lines) + "\n"


def program(template: str, proof: str) -> tuple[str, list[tuple[int, int]]]:
    text = template.replace("@proof", proof)
    locations = [
        (n, line.index("@data") + 1)
        for n, line in enumerate(text.splitlines(), 1)
        if "@data" in line
    ]
    return text.replace("@data", "sorry"), locations


class DelayedValues(unittest.TestCase):
    def check_values(self, template: str) -> None:
        previous = None
        for proof in ("sorry", "(by have witnessStamp : True := trivial; exact sorry)"):
            source, wanted = program(template, proof)
            report = assess({"Packets.lean": source})
            errors = [d for d in report["findings"] if d["severity"] == "error"]
            self.assertEqual([(d["line"], d["column"]) for d in errors], wanted)
            self.assertEqual({d["rule"] for d in errors}, {"COR001"})
            self.assertNotIn("witnessStamp", str(report["findings"]))
            observation = (
                report["score"],
                report["summary"]["program_lines"],
                [d["fingerprint"] for d in errors],
            )
            if previous is not None:
                self.assertEqual(observation, previous)
            previous = observation

    def test_each_order_of_one_to_three_fields(self) -> None:
        source = make_packets()
        self.assertEqual(source.count("def usePacket"), 144)
        self.assertEqual(source.count("@data"), 196)
        self.check_values(source)

    @unittest.skipUnless(shutil.which("lean"), "Needs Lean 4.38.0-rc2")
    def test_native_locations(self) -> None:
        template = "\n".join((make_packets(), NAMED, CONTROL, BRANCHES))
        source, wanted = program(template, "(by have witnessStamp : True := trivial; exact sorry)")
        report = evaluate(source)
        errors = [d for d in report["findings"] if d["severity"] == "error"]
        self.assertEqual([(d["line"], d["column"]) for d in errors], wanted)
        self.assertEqual({d["rule"] for d in errors}, {"COR001"})
        self.assertNotIn("witnessStamp", str(report["findings"]))

    def test_constructor_field_and_helper_order(self) -> None:
        self.check_values(NAMED)

    def test_cleanup_and_delayed_action_in_one_body(self) -> None:
        self.check_values(CONTROL)

    def test_nested_values_and_earlier_sibling_goals(self) -> None:
        self.check_values(BRANCHES)

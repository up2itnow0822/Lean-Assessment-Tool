"""Keep numerical inputs and equivalence relations separate from their laws."""

import shutil
import unittest

from lean_assess.render import render
from lean_assess.scoring import gate
from tests.test_assertions import evaluate
from tests.test_collection_calls import source
from tests.test_signature_order import locations, references

PROOF = "(let _seal := recordId; sorry)"
VALUE = "(by exact sorry)"
EQUIV = "⟨Eq.refl, Eq.symm, Eq.trans⟩"
HEAD = """def recordId := 14
def unpack (v : Vector Nat 1) (r : Rat) (b : BitVec 8) :=
  v.toArray.sum + r.den + b.toNat
"""


def laws():
    lines = [
        "def paired : Setoid Nat where",
        "  r := Eq",
        "  iseqv := ◆",
        "def relation : Setoid Nat := ⟨◇, ◆⟩",
        "def same (_s : Setoid Nat) := true",
        "def accepted := same { r := Eq, iseqv := ◆ }",
        "def nested := same ⟨Eq, ◆⟩",
    ]
    draft = "\n".join(lines).replace("◆", PROOF).replace("◇", VALUE) + "\n"
    return draft, draft.replace(PROOF, EQUIV).replace(VALUE, "Eq")


def numbers():
    lines = [
        "def row : Vector Nat 1 := ⟨#[◇], ◆⟩",
        "def seat : Vector Nat 1 := { size_toArray := ◆, toArray := #[◇] }",
        "def fare : Rat := ⟨◇, 1, ◆, ◆⟩",
        "def price : Rat := { den := ◇, num := 1, reduced := ◆, den_nz := ◆ }",
        "def charge : BitVec 8 := ⟨⟨◇, ◆⟩⟩",
        "def fifth := [0, 1, 2, 3, 8].get ⟨◇, ◆⟩",
        "def pick := List.get [0, 1, 2, 3, 8] {val := ◇, isLt := ◆}",
        "def choice := Vector.get #v[0, 1, 2, 3, 8] ⟨◇, ◆⟩",
        "def byte := UInt8.ofFin ⟨◇, ◆⟩",
        "def bits : BitVec 8 := BitVec.ofFin ⟨◇, ◆⟩",
        "def offset := UInt8.add ⟨⟨⟨◇, ◆⟩⟩⟩ 1",
        "def wrap : Fin 7 := Fin.add ⟨◇, ◆⟩ ⟨◇, ◆⟩",
        "def position (i : Fin (List.get [0, 1, 2, 3, 8] ⟨◇, ◆⟩)) := i.val",
        "def total := unpack ⟨#[◇], ◆⟩ ⟨◇, 1, ◆, ◆⟩ ⟨⟨◇, ◆⟩⟩",
        "def foreignTotal := unpack {toArray := #[◇], size_toArray := ◆}",
        "  {num := ◇, den := 1, den_nz := ◆, reduced := ◆} {toFin := ⟨◇, ◆⟩}",
    ]
    for width in (8, 16, 32, 64):
        lines.append(f"def small{width} : UInt{width} := ⟨⟨⟨◇, ◆⟩⟩⟩")
        lines.append(f"def signed{width} : Int{width} := ⟨⟨⟨⟨◇, ◆⟩⟩⟩⟩")
    # Identical type and field names in a nearer namespace have their own roles.
    lines.extend(
        [
            "namespace Local",
            "structure Setoid where",
            "  r : True",
            "  iseqv : Nat",
            "def localRow : Setoid := { r := ◆, iseqv := ◇ }",
            "def List.get (_ : Unit) (s : Setoid) := s.iseqv",
            "def own := List.get () ⟨◆, ◇⟩",
            "end Local",
        ]
    )
    draft = "\n".join(lines).replace("◇", VALUE).replace("◆", PROOF) + "\n"
    return draft, draft.replace(PROOF, "(by decide)").replace(VALUE, "4")


CHECKS = """#guard row.toArray == #[4]
#guard seat.toArray == #[4]
#guard fare.den == 1
#guard price.den == 4
#guard charge.toNat == 4
#guard fifth == 8 && pick == 8 && choice == 8
#guard byte.toNat == 4 && bits.toNat == 4 && offset.toNat == 5
#guard wrap.val == 1 && position ⟨5, by decide⟩ == 5
#guard Local.own == 4
#guard accepted && nested
#guard Local.localRow.iseqv == 4
#guard total == 9
#guard foreignTotal == 9
#guard small8.toNat + small16.toNat + small32.toNat + small64.toNat == 16
#guard signed8.toInt + signed16.toInt + signed32.toInt + signed64.toInt == 16
"""


def samples():
    law, complete = laws()
    bounds, repaired = numbers()
    return HEAD + law + bounds, HEAD + complete + repaired + CHECKS


def expected_sites(draft: str, value: str = VALUE):
    return [
        (i, column + value.index("sorry") + 1)
        for i, line in enumerate(draft.splitlines(), 1)
        for column in range(len(line))
        if line.startswith(value, column)
    ]


class InitShapes(unittest.TestCase):
    def verify(self, read):
        draft, repaired = samples()
        expected = expected_sites(draft)
        self.assertEqual(len(expected), 31)
        clean = read(repaired)
        self.assertEqual(locations(clean), [])
        self.assertEqual(clean["summary"]["checks"], 15)
        result = read(draft, clean)
        self.assertEqual(locations(result), expected)
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertFalse(gate(result, fail_on="error")["passed"])
        self.assertFalse(any("recordId" in v for v in references(result).values()))
        for fmt in ("html", "json", "sarif", "text", "markdown"):
            self.assertNotIn("_seal", render(result, fmt))

    def test_source(self):
        self.verify(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_lean(self):
        self.verify(evaluate)

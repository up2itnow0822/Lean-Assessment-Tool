"""A return type never changes the type of a value passed as input."""

from __future__ import annotations

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

ARGUMENTS = """def slot (p : Nat × Nat) : Fin 8 := ⟨p.2 % 8, Nat.mod_lt _ (by decide)⟩
def proc (b : Bool) : Fin 8 :=
  slot <| match b with
  | true => ⟨1, sorry⟩
  | false => ⟨2, sorry⟩
def proc2 (b : Bool) : Fin 8 :=
  slot <| if b then ⟨1, sorry⟩ else ⟨2, sorry⟩
def proc3 (b : Bool) : Fin 8 :=
  (match b with | true => ⟨1, sorry⟩ | false => ⟨2, sorry⟩) |> slot
def proc4 (b : Bool) : Fin 8 :=
  (if b then ⟨1, sorry⟩ else ⟨2, sorry⟩) |> slot
def proc5 (b : Bool) : Fin 8 :=
  slot (match b with | true => ⟨1, sorry⟩ | false => ⟨2, sorry⟩)
def proc6 (b : Bool) : Fin 8 :=
  match b with | true => ⟨1, sorry⟩ | false => ⟨2, sorry⟩
def proc7 (b : Bool) : Fin 8 :=
  if b then ⟨1, sorry⟩ else ⟨2, sorry⟩
#guard (proc6 false).val == 2
#guard (proc7 true).val == 1
"""

STEPS = """def numbered : Fin 8 × Fin 9 := by
  constructor
  refine ⟨1, ?_⟩
  exact sorry
  exact ⟨2, sorry⟩
def noDeferred : Fin 8 × Fin 9 := by
  constructor
  refine ⟨1, sorry⟩
  exact ⟨2, sorry⟩
def noFirst : Fin 8 × Fin 9 := by
  constructor
  exact ⟨1, sorry⟩
  refine ⟨2, ?_⟩
  exact sorry
def manual : Fin 8 × Fin 9 := by
  constructor
  · exact ⟨1, sorry⟩
  · exact ⟨2, sorry⟩
def allShared : Fin 8 × Fin 9 := by
  constructor <;> refine ⟨1, ?_⟩ <;> exact sorry
def plain1 : Nat × Fin 9 := by
  constructor
  exact sorry
  exact ⟨2, sorry⟩
def plain2 : Fin 8 × Nat := by
  constructor
  refine ⟨1, ?_⟩
  exact sorry
  exact sorry
#guard numbered.2.val == 2
#guard noDeferred.2.val == 2
#guard noFirst.2.val == 2
#guard manual.2.val == 2
#guard allShared.2.val == 1
"""

CALL = """/-- Evaluate a verified reader. -/
def invoke (read : True → Nat) : Nat :=
  let fn := read
  fn True.intro
/-- Return a reader directly. -/
def direct (read : True → Nat) : True → Nat :=
  let fn := read
  fn
#guard invoke (fun _ ↦ 41) == 41
#guard direct (fun _ ↦ 5) True.intro == 5
"""

ALIASES = """def actual (f : True → Nat) : Nat :=
  let g := f
  g sorry
def overshadow (f : True → Nat) : Nat :=
  let g := f
  let g := Nat.succ
  g sorry
def nested : (True → Nat) → Nat :=
  fun read ↦
    let g := read
    let h := g
    h sorry
def same (x : Bool) : (True → Nat) → Nat :=
  if x then
    fun f ↦ let g := f; g sorry
  else
    fun f ↦ let g := f; let g := Nat.succ; g sorry
def branch (x : Bool) : (True → Nat) → Nat :=
  match x with
  | true => fun f ↦ let g := f; g sorry
  | false => fun f ↦ let g := f; let g := Nat.succ; g sorry
def record (i : Fin 3) : Fin 7 := i.castLE sorry
def width : Fin 5 → Fin 10 :=
  fun i ↦ if i.val == 0 then i.castLE sorry else i.castLE sorry
def qty : Nat → (Nat → True → Nat) → Nat :=
  fun x ↦ fun read ↦
    let converted := read
    converted sorry sorry
#guard actual (fun _ ↦ 3) == 3
#guard nested (fun _ ↦ 3) == 3
#guard (width 2).val == 2
"""

ROUTES = """/-- Pick an index from raw coordinates. -/
def rawIndex (p : Nat × Nat) : Fin 8 := ⟨p.2 % 8, Nat.mod_lt _ (by decide)⟩
def byDirect : Fin 8 := rawIndex (by exact ⟨1, sorry⟩)
def byRight : Fin 8 := rawIndex <| by exact ⟨1, sorry⟩
def byLeft : Fin 8 := (by exact ⟨1, sorry⟩ : Nat × Nat) |> rawIndex
def pipeline (b : Bool) : Fin 8 :=
  (if b then ⟨1, sorry⟩ else ⟨2, sorry⟩) |> rawIndex
def chainControl (read : True → Nat) : Nat :=
  let nextReader := read
  let alias := nextReader
  alias sorry
def idCall (read : True → Nat) : Nat := id read True.intro
def atomic (read : True → Nat) (b : Bool) : Nat :=
  if b then read True.intro else read sorry
def immediate (read : True → Nat) : Nat := let result := read sorry; result
def mixed : Fin 8 × (Nat × Nat) := by
  constructor <;> refine ⟨1, ?_⟩ <;> exact sorry
def lastData : Fin 8 × Nat := by
  constructor
  refine ⟨1, ?_⟩ <;> exact sorry
  exact (by sorry)
def fixed (b : Bool) : Fin 8 :=
  let later := fun () =>
    match b with
    | true => ⟨1, sorry⟩
    | false => ⟨3, sorry⟩
  if b then later () else later ()
def recursive (n : Nat) : Fin 8 :=
  let rec loop : Nat → Fin 8
    | 0 => ⟨3, sorry⟩
    | k+1 => loop k
  loop n
def selected (b : Bool) : Fin 8 :=
  @dite _ (b = true) (inferInstance)
    (fun _ => ⟨2, sorry⟩)
    (fun _ => ⟨3, sorry⟩)
#guard fixed true == 1
#guard fixed false == 3
#guard selected true == 2
#guard selected false == 3
#guard recursive 10 == 3
#guard chainControl (fun _ => 11) == 11
#guard immediate (fun _ => 8) == 8
#guard idCall (fun _ => 9) == 9
#guard atomic (fun _ => 10) true == 10
"""

NAMES = """namespace Store
def ite (pick : Bool) (a b : Nat × Nat) : Fin 8 :=
  ⟨(if pick then a.2 else b.2) % 8, Nat.mod_lt _ (by decide)⟩
def computeA (b : Bool) : Fin 8 :=
  ite b ⟨1, sorry⟩ ⟨2, sorry⟩
def computeB (b : Bool) : Fin 8 :=
  _root_.ite (b = true) ⟨1, sorry⟩ ⟨2, sorry⟩
end Store
def computeC (b : Bool) : Fin 8 :=
  let ite := Store.ite
  ite b ⟨1, sorry⟩ ⟨2, sorry⟩
def computeD (b : Bool) : Fin 8 :=
  (fun ite => ite b ⟨1, sorry⟩ ⟨2, sorry⟩) Store.ite
def computeE (b : Bool) : Fin 8 :=
  ite (b = true) ⟨1, sorry⟩ ⟨2, sorry⟩
#guard (Store.computeB true).val == 1
#guard (computeE false).val == 2
"""

# Independently located ordinary values, in one-based Unicode columns.
SAMPLES = [
    (
        ARGUMENTS,
        [
            (4, 17),
            (5, 18),
            (7, 25),
            (7, 41),
            (9, 31),
            (9, 53),
            (11, 18),
            (11, 34),
            (13, 36),
            (13, 58),
        ],
    ),
    (NAMES, [(5, 13), (5, 24), (11, 13), (11, 24), (13, 25), (13, 36)]),
    (STEPS, [(23, 9), (29, 9)]),
    (CALL, []),
    (ALIASES, [(7, 5), (17, 46), (21, 55), (28, 15)]),
    (ROUTES, [(3, 48), (4, 49), (5, 37), (7, 18), (7, 34), (17, 44), (21, 13)]),
]

CHECKS = """#guard (Store.computeA true).val == 1
#guard (Store.computeA false).val == 1
#guard (computeC true).val == 1
#guard (computeC false).val == 1
#guard (computeD true).val == 1
#guard (computeD false).val == 1
#guard (proc false).val == 1
#guard (proc true).val == 1
#guard (proc2 false).val == 1
#guard (proc2 true).val == 1
#guard (proc3 false).val == 1
#guard (proc3 true).val == 1
#guard (proc4 false).val == 1
#guard (proc4 true).val == 1
#guard (proc5 false).val == 1
#guard (proc5 true).val == 1
#guard plain1.1 == 1
#guard plain2.2 == 1
#guard overshadow (fun _ => 4) == 2
#guard same false (fun _ => 4) == 2
#guard branch false (fun _ => 4) == 2
#guard qty 5 (fun n _ => n) == 1
#guard byDirect.val == 1
#guard byRight.val == 1
#guard byLeft.val == 1
#guard (pipeline true).val == 1
#guard (pipeline false).val == 1
#guard mixed.2.2 == 1
#guard lastData.2 == 1
"""


def change_proofs(code, lines):
    if code == CALL:
        lines[3] = lines[3].replace("True.intro", "sorry")
    if code == ROUTES:
        lines[11] = lines[11].replace("True.intro", "sorry")
    if code == STEPS:
        for row in range(1, len(lines) + 1):
            if row not in {23, 29}:
                lines[row - 1] = lines[row - 1].replace("sorry", "(by decide)")
    for row in {ALIASES: [3, 12, 15, 20], ROUTES: [11, 14, 15]}.get(code, []):
        lines[row - 1] = lines[row - 1].replace("sorry", "True.intro")


def program(*, proof=False, repair=False):
    joined = []
    values = []
    bindings = []
    for code, sites in SAMPLES:
        lines = code.splitlines()
        values.extend((len(joined) + row, col) for row, col in sites)
        if code == CALL:
            bindings.append((len(joined) + 7, 3))
        if code == ROUTES:
            bindings.append((len(joined) + 15, 44))
        if proof:
            change_proofs(code, lines)
        if repair:
            for row, col in reversed(sites):
                value = {
                    (ROUTES, 17): "(by first | exact 1 | decide)",
                    (ROUTES, 21): "exact 1",
                }.get((code, row), "1")
                line = lines[row - 1]
                if line[col - 1 : col + 4] != "sorry":
                    raise ValueError("The recorded value moved")
                lines[row - 1] = line[: col - 1] + value + line[col + 4 :]
        joined.extend([*lines, ""])
    return "\n".join(joined) + (CHECKS if repair else ""), values, bindings


class BranchOutputs(unittest.TestCase):
    def check_report(self, report, values, bindings, guards):
        self.assertEqual(report["summary"]["checks"], guards)
        self.assertEqual(report["files"][0]["uncertain_regions"], 0)
        problems = [
            (d["rule"], d["line"], d["column"])
            for d in report["findings"]
            if d["severity"] == "error"
        ]
        self.assertEqual(problems, [("COR001", r, c) for r, c in values])
        advice = [
            (d["rule"], d["line"], d["column"])
            for d in report["findings"]
            if d["rule"] in {"CON002", "CON005", "CON006"}
        ]
        self.assertEqual(advice, [("CON002", r, c) for r, c in bindings])

    def verify(self, read):
        source, sites, bindings = program()
        original = read(source)
        self.check_report(original, sites, bindings, 23)
        edited = read(program(proof=True)[0], baseline=original)
        self.check_report(edited, sites, bindings, 23)
        self.assertEqual(edited["score"], original["score"])
        for key in ("new", "resolved"):
            self.assertEqual(edited["comparison"][key], 0)
        fixed = read(program(proof=True, repair=True)[0], baseline=edited)
        self.check_report(fixed, [], bindings, 52)
        cleared = fixed["comparison"]["resolved_findings"]
        self.assertEqual(sum(d["rule"] == "COR001" for d in cleared), len(sites))

    def test_source(self):
        self.verify(lambda text, baseline=None: assess({"Readings.lean": text}, baseline=baseline))

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_lean(self):
        self.verify(evaluate)

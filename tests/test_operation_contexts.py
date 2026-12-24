"""Positions that share spelling with API names but bind data or patterns."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate
from .test_operations import op_rows
from .test_recursive_blocks import source

FIELDS = """open IO.Process
structure Flags where
  panic : Nat
  run : Nat
  output : Nat
  get! : Nat
  head! : Nat
  dbgTrace : Nat
  sorryAx : Nat
  unsafeCast : Nat
  count : Nat := sorryAx + panic
inductive Label where
  | run
  | output
  | panic
  | get!
def sample : Flags where
  panic := 2
  run := 3
  output := 4
  get! := 5
  head! := 6
  dbgTrace := 7
  sorryAx := 8
  unsafeCast := 9
def sum (f : Flags) := f.run + f.panic + f.get! + f.head! + f.output + f.dbgTrace + f.sorryAx + f.unsafeCast
#guard sum sample == 44
#guard sample.count == 10
def code : Label → Nat
  | .panic => 1
  | .get! => 2
  | .run => 3
  | .output => 4
#guard code .get! == 2
def trueRef := IO.Process.run
"""

LOCALS = """open IO.Process
def defBind (panic := 5) : Nat := panic + 1
#guard defBind == 6
def second (run := 4) (k := run) : Nat := run + k
#guard second == 8
def total {run : Nat} : Nat := run
#guard total (run := 12) == 12
def ordinary (run : Nat) : Nat := run
def assign : Nat := ordinary (run := 0)
def branch (x : Nat) := if let some output := some x then output else 0
def recursive (n : Nat) : Nat :=
  let rec run : Nat → Nat
    | 0 => 0
    | k+1 => run k + 1
  run n
#guard recursive 5 == 5
def localCase (n : Nat) : Nat :=
  match (some n, true) with
  | (some output, true) => output
  | _ => 0
def side : Nat := Id.run do
  let mut output := 1
  for run in [2, 3] do output := output + run
  return output
#guard side == 6
def readName (run : Nat) := (run, IO.Process.run)
def pick := let run := run; run
def one := (fun run : Nat => run) 6
def nextItem := (fun output : Nat => output) 7
def shadowed (run := 6) := (run, IO.Process.run)
def more (n : Option Nat) : Nat := Id.run do
  let some value := n | panic "no input"
  return value
"""


class UseContexts(unittest.TestCase):
    def check(self, read):
        report = read(FIELDS)
        self.assertEqual(report["summary"]["checks"], 3)
        self.assertEqual(
            [(r["rule"], r["declaration"]) for r in op_rows(report)], [("SEC004", "trueRef")]
        )
        report = read(LOCALS)
        self.assertEqual(report["summary"]["checks"], 5)
        self.assertCountEqual(
            [(r["line"], r["column"], r["rule"]) for r in op_rows(report)],
            [(26, 35, "SEC004"), (27, 24, "SEC004"), (30, 34, "SEC004"), (32, 25, "COR002")],
        )
        arrows = read("""open IO.Process
def fromType : (run : Nat) → SpawnArgs → IO String := fun _ => run
def fromBody : (x : Nat) → Nat := fun run => run
def throughDefault (run := 7) := run + 3
def usingType : (panic : Nat) → String → Nat := fun _ => panic
def fromOuter (run : Nat) : (x : Nat) → Nat := fun n => run + n
def shadowAgain : (n : Nat) → Nat := fun panic => panic + 1
""")
        self.assertCountEqual(
            [(r["line"], r["column"], r["rule"]) for r in op_rows(arrows)],
            [(2, 64, "SEC004"), (5, 58, "COR002")],
        )

    def test_source_locations(self):
        self.check(source)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_elaborated_locations(self):
        self.check(evaluate)

    def test_scanning_standard_declarations_preserves_uses(self):
        files = {
            "List.lean": "namespace List\nopaque head! (xs : List Nat) : Nat\nend List\n",
            "Consumer.lean": "import List\ndef top (xs : List Nat) := xs.head!\n",
        }

        rows = op_rows(assess(files))
        self.assertEqual([(r["path"], r["rule"]) for r in rows], [("Consumer.lean", "COR003")])

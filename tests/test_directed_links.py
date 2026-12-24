"""Distinguish ordinary Lean identifiers and typed values from tactic syntax."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

CALLS = """def floorRate : Nat := 9
def next (x : Nat) := x + 1
def intro (x : Nat) := x + 2
def rintro (x : Nat) := x + 3
def obtain (x : Nat) := x + 4
def case (x : Nat) := x + 5
def rename_i (x : Nat) := x + 6

def rolled := next floorRate
def grouped := next (floorRate)
def localCall := let next (x : Nat) := x + 2; next floorRate
def nested := intro (rintro floorRate)
def exampleCase := case floorRate
def fallback := obtain floorRate
def renamed := rename_i floorRate
def asTerm : Nat := by exact next floorRate
def scopedIntro : Nat → Nat := by
  intro floorRate
  exact next floorRate
def branches (b : Bool) : Nat := by
  cases b
  next => exact 4
  case true => exact 7
def casesOf (b : Bool) : Nat := by
  cases b
  next => exact next floorRate
  next => exact 8
def namedCase (b : Bool) : Nat := by
  cases b
  case false => exact case floorRate
  case true => exact 7

#guard rolled == 10
#guard grouped == 10
#guard localCall == 11
#guard nested == 14
#guard exampleCase == 14
#guard fallback == 13
#guard renamed == 15
#guard asTerm == 10
#guard scopedIntro 2 == 3
#guard branches false == 4
#guard casesOf false == 10
#guard namedCase false == 14
"""

VALUES = """structure Counter where
  ticks : Nat
def Counter.tick (c : Counter) : Counter := ⟨c.ticks + 1⟩
def Counter.read (c : Counter) : Nat := c.ticks

structure Clock where
  ticks : Nat
def Clock.read (c : Clock) : Nat := c.ticks + 10

def tick := 18
def read := 19
def ticks := 20
def start : Counter := ⟨7⟩
def finish : Clock := ⟨8⟩
def direct := start.tick.read + finish.read
def explicit := (start : Counter).read
def grouped := (start).tick.read + (finish).read
def once := (start.tick).read
def field := start.ticks
def swap : Nat :=
  let start : Clock := finish
  start.read
def copy : Nat :=
  let c := start
  c.tick.read
def localCopy (x : Counter) : Nat :=
  let measured := x
  measured.read
def simpleId (x : Counter) : Nat := (id x).read
def localId (x : Counter) : Nat :=
  let id (_ : Counter) : Clock := finish
  (id x).read
def signatureUse (x : Counter) (_h : x.read = x.read) : Nat := 5
def throughAlias : Nat :=
  let c := start.tick
  c.read
def restore (start : Clock) : Nat := start.read + _root_.start.read
def proof (n : Nat) : Nat :=
  have _h : start.read = start.read := rfl
  n

namespace Hold
def start : Clock := ⟨16⟩
def inspect := start.read
end Hold

def qualified := Hold.start.read
#guard direct == 26
#guard explicit == 7
#guard grouped == 26
#guard once == 8
#guard field == 7
#guard swap == 18
#guard copy == 8
#guard localCopy start == 7
#guard simpleId start == 7
#guard localId start == 18
#guard signatureUse start rfl == 5
#guard throughAlias == 8
#guard restore finish == 25
#guard proof 2 == 2
#guard Hold.inspect == 26
#guard qualified == 26
"""


FLOWS = """structure Meter where
  amount : Nat
def Meter.raise (x : Meter) (n : Nat) : Meter := ⟨x.amount + n⟩
def Meter.value (x : Meter) : Nat := x.amount
def Meter.lower (x : Meter) (n : Nat) : Meter := ⟨x.amount - n⟩
def makeMeter (n m : Nat) : Meter := ⟨n + m⟩

def amount : Nat := 1
def value : Nat := 9
def lower (n : Nat) := n
def parenthesized (x : Meter) := (x.raise 2).value
def computed (x : Meter) := (x.raise (amount + 1)).value
def fromCall := (makeMeter 2 4).value
def stepped (x : Meter) := x.raise 3 |>.lower 1 |>.value
def folded (x : Meter) := (x.raise 3 |>.lower 1).value
def fromTypedTactic (x : Meter) := (by exact x : Meter).value
def viaInput (x : Meter) := x |>.value
def viaGroup (x : Meter) := ((x.raise 2).lower 1).value
structure Dial where
  setting : Nat
def Dial.value (d : Dial) := d.setting + 10
def Meter.unit (x : Meter) : Meter := x.raise 1
def present (x : Meter) : Dial := ⟨x.amount⟩
def nestedArgument (x : Meter) := (present (x.raise 2).unit).value
def pipedArgument (x : Meter) := present (x.raise 2).unit |>.value
def indirect (x : Meter) :=
  let step := x.raise
  step 2 |>.value

#guard parenthesized ⟨5⟩ == 7
#guard computed ⟨5⟩ == 7
#guard fromCall == 6
#guard stepped ⟨5⟩ == 7
#guard folded ⟨5⟩ == 7
#guard fromTypedTactic ⟨5⟩ == 5
#guard viaInput ⟨5⟩ == 5
#guard viaGroup ⟨5⟩ == 6
#guard indirect ⟨5⟩ == 7
#guard nestedArgument ⟨5⟩ == 18
#guard pipedArgument ⟨5⟩ == 18
"""


class DirectedLinks(unittest.TestCase):
    def check(self, result, expected):
        self.assertEqual([f["message"] for f in result["findings"] if f["severity"] == "error"], [])
        self.assertFalse(result["summary"].get("unconfirmed_checks"))
        refs = {u["name"]: u["references"] for u in result["files"][0]["declarations"]}
        for name, targets in expected.items():
            with self.subTest(name=name):
                self.assertEqual(refs[name], sorted(targets.split()))

    def calls(self, reader):
        self.check(
            reader(CALLS),
            {
                "rolled": "floorRate next",
                "grouped": "floorRate next",
                "localCall": "floorRate",
                "nested": "floorRate intro rintro",
                "exampleCase": "case floorRate",
                "fallback": "floorRate obtain",
                "renamed": "floorRate rename_i",
                "asTerm": "floorRate next",
                "scopedIntro": "next",
                "branches": "",
                "casesOf": "floorRate next",
                "namedCase": "case floorRate",
            },
        )

    def values(self, reader):
        self.check(
            reader(VALUES),
            {
                "direct": "start finish Clock.read Counter.tick Counter.read",
                "explicit": "start Counter Counter.read",
                "grouped": "start finish Clock.read Counter.tick Counter.read",
                "once": "start Counter.tick Counter.read",
                "field": "start",
                "swap": "finish Clock Clock.read",
                "copy": "start Counter.tick Counter.read",
                "localCopy": "Counter Counter.read",
                "simpleId": "Counter Counter.read",
                "localId": "Counter Clock Clock.read finish",
                "signatureUse": "Counter Counter.read",
                "throughAlias": "start Counter.tick Counter.read",
                "restore": "start Clock Clock.read Counter.read",
                "proof": "",
                "Hold.inspect": "Hold.start Clock.read",
                "qualified": "Hold.start Clock.read",
            },
        )

    def test_duplicate_receivers_cannot_supply_a_method(self):
        prefix = VALUES.split("def start :", 1)[0]
        for other in ("start", "«start»"):
            definitions = ["def start : Counter := ⟨1⟩", f"def {other} : Clock := ⟨2⟩"]
            for order in (definitions, definitions[::-1]):
                for body in ("start.read", "(start).read", "let x := start; x.read"):
                    text = prefix + "\n".join([*order, f"def useBoth := {body}", ""])
                    with self.subTest(order=order, body=body):
                        result = assess({"Timing.lean": text})
                        self.assertIn("COR008", {d["rule"] for d in result["findings"]})
                        refs = result["files"][0]["declarations"][-1]["references"]
                        self.assertTrue({"Counter.read", "Clock.read"}.isdisjoint(refs))
                        self.assertEqual(refs, ["start"] if other == "start" else [])

    def flows(self, reader):
        self.check(
            reader(FLOWS),
            {
                "parenthesized": "Meter Meter.raise Meter.value",
                "computed": "Meter Meter.raise Meter.value amount",
                "fromCall": "Meter.value makeMeter",
                "stepped": "Meter Meter.lower Meter.raise Meter.value",
                "folded": "Meter Meter.lower Meter.raise Meter.value",
                "fromTypedTactic": "Meter Meter.value",
                "viaInput": "Meter Meter.value",
                "viaGroup": "Meter Meter.lower Meter.raise Meter.value",
                "indirect": "Meter Meter.raise Meter.value",
                "nestedArgument": "Meter Meter.raise Meter.unit present Dial.value",
                "pipedArgument": "Meter Meter.raise Meter.unit present Dial.value",
            },
        )

    def test_unfinished_and_function_values_do_not_receive_result_methods(self):
        prefix = FLOWS.split("#guard", 1)[0]
        for body in ("x.raise", "fun (_ : Nat) => x", "x.raise 2 + x", "makeMeter 5"):
            with self.subTest(body=body):
                text = prefix + f"def draft (x : Meter) := ({body}).value\n"
                row = assess({"Meters.lean": text})["files"][0]["declarations"][-1]
                self.assertNotIn("Meter.value", row["references"])
                self.assertNotIn("value", row["references"])

    def test_completed_applications(self):
        self.flows(lambda body: assess({"Meters.lean": body}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_applications(self):
        self.flows(evaluate)

    def test_ordinary_calls(self):
        self.calls(lambda body: assess({"Timing.lean": body}))

    def test_file_values(self):
        self.values(lambda body: assess({"Timing.lean": body}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_calls(self):
        self.calls(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_values(self):
        self.values(evaluate)

"""Regression cases for the boundaries between local programs, proofs and display names."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate

INDENTS = """/-- Add two amounts. -/
def wide (n : Nat) : Nat :=
        n + (have _h : True := trivial; n + 1)

/-- Add one amount. -/
def second (p : Bool) (n : Nat) : Nat :=
        if p then have _h : True := trivial; n else n + 1

#guard wide 4 == 9
#guard second true 5 == 5
#guard second false 5 == 6
"""

GAPS = """/-- Keep a value after witnessing it. -/
def keep (n : Nat) (_h : True := trivial) : Nat := n

/-- Keep the first value. -/
def first : Nat := keep 1 trivial




def second : Nat := 2
#guard first == 1
#guard second == 2
"""

TIMERS = """/-- Choose a delay. -/
def delay (p : Bool) (n : Nat) : Nat :=
  if p then
    have _h : True := trivial
    n + 1
  else n + 1

/-- Choose a delay. -/
def delayBack (p : Bool) (n : Nat) : Nat :=
  if p then n + 1
  else
    have _h : True := trivial
    n + 1

#guard delay true 3 == 4
#guard delay false 5 == 6
#guard delayBack true 3 == 4
#guard delayBack false 5 == 6
"""

LAYOUT = """def free (locked : Bool) (active : Bool) : Bool :=
  let permit := if locked then false else true
  permit && active

def tally (locked : Bool) (n : Nat) : Nat :=
  let count := if locked then n + 1 else n + 1
  count * 2

def later (locked : Bool) : IO Bool := do
  let ok := if locked then false else true
  pure ok

#guard free false true
#guard !(free true true)
#guard tally false 5 == 12
#guard tally true 5 == 12
def continuation (p : Bool) (n : Nat) : Nat :=
  let amount := if p then n + 1 else n + 1
                  + 2
  amount
#guard continuation true 7 == 8
#guard continuation false 7 == 10
"""

OBSERVED = """/-- Keep the test visible. -/
def observed (p : Bool) (n : Nat) : Nat :=
  if (dbgTraceVal p) then n + 2 else n + 2

/-- Keep the assertion. -/
def checked (p : Bool) (n : Nat) : Nat :=
  if (assert! p; p) then n + 2 else n + 2

/-- Invert only after tracing. -/
def invertTrace (p : Bool) : Bool :=
  if (dbgTraceVal p) then false else true

/-- Invert after checking. -/
def invertCheck (p : Bool) : Bool :=
  if (assert! p; p) then false else true
def checkAgain (p : Bool) : Bool :=
  if (debug_assert! p; p) then false else true
"""

ANNOTATIONS = """def standalone := show True by exact sorry
def inParens := ((show True from sorry))
def proposition := show Prop from True
def unfinished := show Nat by exact sorry
def grouped := (show Bool from (by exact sorry))
def visible : Nat := (show True from trivial) |> fun _ => (sorry : Nat)
def shifted (x : Nat) : Nat :=
  let _ok := show x = x by rfl
  sorry
def unknown (k : True → Nat) : Nat :=
  k (show True from sorry)
def typed (x : Nat) := (show Nat from x, (sorry : Nat))
def pair (x : Nat) := ((fun (_ : True) => x) (show True from sorry), (sorry : Nat))
def localType (True : Type) : True :=
  show True from sorry
def receive (_n : Nat) (_h : True) := 7
def defaultTerm : Nat := receive (show Nat by exact sorry) (show True from sorry)
"""

EVIDENCE = """/-- Return the supplied count. -/
def repeatsInProof (p : Bool) (n : Nat) : Nat :=
  let _evidence := (show True from
    (fun (_ : Nat) => True.intro) (if p then n + 1 else n + 1))
  n

/-- Return the supplied count. -/
def boolInProof (p : Bool) (n : Nat) : Nat :=
  let _evidence := (show True from
    (fun (_ : Bool) => True.intro) (if p then false else true))
  n

#guard repeatsInProof true 5 == 5
#guard boolInProof false 6 == 6
/-- Return the supplied number. -/
def preserve (p : Bool) (n : Nat) : Nat :=
  let _ok := (show (if p then n + 1 else n + 1) = n + 1 from by split <;> rfl)
  n
/-- Return the supplied number. -/
def preserveBool (p : Bool) (n : Nat) : Nat :=
  let _ok := (show (if p then false else true) = !p from by cases p <;> decide)
  n
#guard preserve false 1 == 1
#guard preserveBool true 9 == 9
def explicit (p : Bool) (n : Nat) :=
  (show (if p then n + 1 else n + 1) = n + 1 from by split <;> rfl)

def trueData (p : Bool) : Bool :=
  (show Bool from if p then false else true)

def consume (_h : True) (n : Nat) : Nat := n

def useProof (p : Bool) (n : Nat) : Nat :=
  consume (show True from (fun (_ : Bool) => True.intro) (if p then false else true))
    (if p then n + 1 else n + 1)
#guard trueData false
#guard useProof false 5 == 6
"""

PATTERNS = """def byMatch3 (p : Bool) (q : Bool) : Bool :=
  match p with
  | true => if q then false else true
  | false => if q then false else true
def byMatch4 (p : Bool) (q : Bool) : Bool :=
  match p with
  | .true => if q then false else true
  | .false => if q then false else true
def byMatch5 (p : Bool) (q : Bool) : Bool :=
  match p with
  | Bool.true => if q then false else true
  | Bool.false => if q then false else true
def resultGuard (q : Bool) : Bool := if q then .false else .true
def resultGuard2 (q : Bool) : Bool := if q then Bool.false else .true
def resultGuard3 (q : Bool) : Bool := if q then .false else Bool.true
def qualifiedBif (p : Bool) : Bool := bif p then .false else .true
inductive Signal where | true | false
open Signal in
def customGuard (q : Bool) : Signal := if q then false else true
#guard byMatch3 true false
#guard !(byMatch3 false true)
#guard byMatch4 true false
#guard !(byMatch4 false true)
#guard byMatch5 true false
#guard !(byMatch5 false true)
#guard resultGuard false
#guard !(resultGuard true)
#guard resultGuard2 false
#guard !(resultGuard2 true)
#guard resultGuard3 false
#guard !(resultGuard3 true)
#guard qualifiedBif false
#guard !(qualifiedBif true)
def typedData (p : Bool) : Signal := if p then .false else .true
def indirect (p : Bool) : Bool :=
  let s : Signal := if p then .false else .true
  match s with
  | .true => false
  | .false => true
#guard indirect false == false
namespace Colors
inductive Bool where | true | false
def steady (p : _root_.Bool) : Bool := if p then .false else .true
def reversed (p : _root_.Bool) : _root_.Bool := if p then .false else .true
#guard reversed false
#guard !(reversed true)
end Colors
def tested (p : Bool) : Bool :=
  if p then true else
    let s : Signal := if p then .false else .true
    match s with
    | .true => false
    | .false => true
#guard tested true
"""

SCOPES = """def rate : Nat := 2
def argument : Nat := (fun (rate : Nat) => rate + 1) 6
def selectRate (n : Option Nat) : Nat :=
  match n with
  | some rate => rate
  | none => 0
def nestedRate : Nat := (let rate := 5; rate) + rate

#guard argument == 7
#guard selectRate (some 8) == 8
#guard nestedRate == 7
def selfBinding : Nat := let rate := rate + 1; rate
def closure (input : Nat) := (fun (rate : Nat) => rate + 1) input + rate
def alternative (input : Option Nat) : Nat :=
  match input with
  | some rate => rate + 1
  | none => rate
def captured (input : Nat) : Nat :=
  let next (rate : Nat) := rate + 2
  next input
def named (rate : Nat) : Nat := rate
def labelled : Nat := named (rate := 6)
def shadowProof : Nat :=
  have rate : True := by trivial
  17

#guard selfBinding == 3
#guard closure 4 == 7
#guard alternative none == 2
#guard captured 2 == 4
#guard labelled == 6
#guard shadowProof == 17
"""


def scan(text):
    return assess({"Readings.lean": text})


def suggestions(report):
    return [
        (d["declaration"], d["rule"])
        for d in report["findings"]
        if d["rule"] in {"CON007", "CON008"}
    ]


class ReviewScopes(unittest.TestCase):
    def check(self, read, source):
        result = read(source)
        errors = [f["message"] for f in result["findings"] if f["severity"] == "error"]
        self.assertEqual(errors, [])
        self.assertFalse(result["summary"].get("unconfirmed_checks"))
        return result

    def layout(self, read):
        result = self.check(read, LAYOUT + OBSERVED)
        self.assertEqual(
            suggestions(result),
            [("free", "CON007"), ("tally", "CON008"), ("later", "CON007")],
        )

    def annotations(self, read):
        result = read(ANNOTATIONS)
        self.assertEqual(
            [
                f["message"]
                for f in result["findings"]
                if f["severity"] == "error" and f["rule"] != "COR001"
            ],
            [],
        )
        self.assertEqual(result["summary"]["proofs_excluded"], 2)
        self.assertEqual(
            [f["line"] for f in result["findings"] if f["rule"] == "COR001"],
            [4, 5, 6, 9, 12, 13, 15, 17],
        )

    def test_data_and_proof_show_terms(self):
        self.annotations(scan)

    def proofs(self, read):
        result = self.check(read, EVIDENCE)
        self.assertEqual(result["summary"]["proofs_excluded"], 1)
        self.assertEqual(suggestions(result), [("trueData", "CON007"), ("useProof", "CON008")])
        original = EVIDENCE.split("def explicit", 1)[0]
        changed = original.replace("if p then n + 1 else n + 1", "n + 1").replace(
            "if p then false else true", "!p"
        )
        # Replacing both sides by reflexive terms needs only reflexivity.
        changed = changed.replace("split <;> rfl", "rfl").replace("cases p <;> decide", "rfl")
        a = self.check(read, original)
        b = self.check(read, changed)
        self.assertEqual(a["score"], b["score"])
        self.assertEqual(a["findings"], b["findings"])
        self.assertEqual(a["summary"], b["summary"])

    def spacing(self, read):
        for source, proof, code, count in (
            (GAPS, " 1 trivial", "FMT007", 1),
            (INDENTS, "have _h : True := trivial; ", "FMT006", 2),
        ):
            repaired = source.replace(proof, " 1" if code == "FMT007" else "")
            reference = self.check(read, repaired)
            self.assertEqual(sum(f["rule"] == code for f in reference["findings"]), count)
            variants = [source, source.replace(":= trivial;", ":= (by\n          trivial);")]
            for text in set(variants):
                annotated = self.check(read, text)
                self.assertEqual(annotated["score"], reference["score"])
                self.assertEqual(
                    [(f["rule"], f["fingerprint"]) for f in annotated["findings"]],
                    [(f["rule"], f["fingerprint"]) for f in reference["findings"]],
                )

    def test_unchanged_layout_around_internal_proofs(self):
        self.spacing(scan)

    def timers(self, read):
        plain = TIMERS.replace("    have _h : True := trivial\n", "")
        reference = self.check(read, plain)
        annotated = self.check(read, TIMERS)
        self.assertEqual(suggestions(reference), [("delay", "CON008"), ("delayBack", "CON008")])
        self.assertEqual(suggestions(annotated), suggestions(reference))
        self.assertEqual(annotated["score"], reference["score"])
        fields = ("fingerprint", "move_key")
        before = [[f.get(key) for key in fields] for f in reference["findings"]]
        self.assertEqual([[f.get(key) for key in fields] for f in annotated["findings"]], before)

    def patterns(self, read):
        expected = [unit for unit in ("byMatch3", "byMatch4", "byMatch5") for _ in range(2)] + [
            "resultGuard",
            "resultGuard2",
            "resultGuard3",
            "qualifiedBif",
            "Colors.reversed",
        ]
        self.assertEqual(
            suggestions(self.check(read, PATTERNS)), [(name, "CON007") for name in expected]
        )

    def names(self, read):
        report = self.check(read, SCOPES)
        refs = {u["name"]: u["references"] for u in report["files"][0]["declarations"]}
        self.assertEqual(
            {key: values for key, values in refs.items() if values},
            {
                "nestedRate": ["rate"],
                "selfBinding": ["rate"],
                "closure": ["rate"],
                "alternative": ["rate"],
                "labelled": ["named"],
            },
        )

    def test_even_inner_proofs_preserve_the_suggestion_and_gate_input(self):
        self.timers(scan)

    def test_condition_layout_and_observable_controls(self):
        self.layout(scan)

    def test_whole_and_embedded_proofs(self):
        self.proofs(scan)

    def test_explicit_bool_return_and_match_arms(self):
        self.patterns(scan)

    def test_duplicate_names_do_not_depend_on_spelling_order(self):
        names = ["def tune := 7", "def «tune» := 9"]
        for order in (names, names[::-1]):
            report = scan("\n".join([*order, "def readTune := tune", ""]))
            self.assertIn("COR008", {f["rule"] for f in report["findings"]})
            file = report["files"][0]
            self.assertEqual(file["cohesion"]["links"], 0)
            self.assertEqual([u["references"] for u in file["declarations"]], [[], [], []])

    def test_references_follow_local_names(self):
        self.names(scan)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_annotations(self):
        self.annotations(evaluate)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_evidence(self):
        for check in (
            self.layout,
            self.proofs,
            self.patterns,
            self.names,
            self.timers,
            self.spacing,
        ):
            with self.subTest(check=check.__name__):
                check(evaluate)

"""Regression pairs for Lean's three field grammars and dependent record defaults."""

import json
import shutil
import subprocess
import unittest

from lean_assess.engine import assess
from lean_assess.render import render

from .test_cli import cli
from .test_coursework import holes

MIXED = """def active : Bool := true
structure Message where
  wrap ::
    active : Type
    value : active := sorry
def message : Message := ⟨Nat, sorry⟩
abbrev approved := Nat
structure Signoff where
  certify ::
    approved : Prop
    valid : approved := sorry
def checked : Signoff := ⟨True, sorry⟩
structure Parcel where
  issue ::
    size : Nat
    valid : True
def sent : Parcel := { size := sorry, valid := by have proofBranch749 : True := trivial; exact proofBranch749 }
def received : Parcel := { valid := by have proofBranch749 : True := trivial; exact sorry, size := sorry }
def updated (p : Parcel) : Parcel := { p with valid := by have proofBranch749 : True := trivial; exact sorry }
def created : Parcel where size := sorry; valid := by have proofBranch749 : True := trivial; exact sorry
def delivered : Parcel where valid := by { have proofBranch749 : True := trivial; exact sorry }; size := sorry
def byName : Parcel := Parcel.issue (valid := sorry) (size := sorry)
def short : Parcel := .issue sorry sorry
def byOrder : Parcel := Parcel.issue sorry sorry
structure Window where
  label : String := sorry
  stable (n : Nat) : n + 0 = n := sorry
def openWindow : Window := ⟨sorry, sorry⟩
class Verified (k : Nat) where
  done : ∀ n : Nat, k + n = k + n
instance : Verified 4 := sorry
structure Switch where
  on : Bool
  messages : Type
example (s : Switch) : s.on := sorry
def load (s : Switch) : s.messages := sorry
class Ordered where
  correct : True := by have proofBranch749 : True := trivial; exact sorry
def correct : Ordered := sorry
structure AllDone : Sort 0 where
  done : True
structure Ticket : Sort 1 where
  done : True
def done : AllDone := sorry
def ticket : Ticket := sorry
"""
RANGES = [[29, 30], [31, 31], [35, 35], [37, 38], [39, 39], [40, 41], [44, 44]]
DATA = [5, 6, 17, 18, 20, 21, 22, 23, 24, 26, 28, 36, 45]
SHORT = MIXED.replace("have proofBranch749 : True := trivial; exact proofBranch749", "trivial")
SHORT = SHORT.replace("have proofBranch749 : True := trivial; exact sorry", "trivial")


def unfinished(text: str) -> list[tuple[int, int]]:
    lines = text.splitlines()
    positions = []
    for i in DATA:
        line = lines[i - 1]
        index = line.index("sorry") if i in {20, 23, 24, 28} else line.rindex("sorry")
        positions.append((i, index + 1))
    return positions


DOCUMENTED = """structure Info where
  /-- Constructor -/ wrap ::
    /-- Owner -/ title : String
    on : Bool
    /-- Evidence -/ law (n : Nat) : n = n
def first : Info where
  title := sorry
  on := sorry
  law n := by have proofBranch749 : True := trivial; exact sorry
def other : Info := ⟨sorry, true, sorry⟩
def all : Info := sorry
"""


LOCAL_TYPES = """structure Audit where
  active : Bool
  valid : let ok := active; ok := sorry
  contents : let A := Nat; A := sorry
def sent : Audit := ⟨true, sorry, sorry⟩
structure Law where
  valid : let x := 4; x = 4
def accepts : Law := sorry
"""


INHERITANCE = """class Certified (n : Nat) where
  valid : n = n
class Minimal (n : Nat) where
  low : n ≤ n
class Audited (n : Nat) extends Certified n where
  verified : n ≤ n
class Named (n : Nat) extends original : Certified n where
  verified : n ≤ n
class Sufficient (n : Nat) extends Certified n, Minimal n
class Combination (n : Nat) extends Minimal n, Certified n where
  supplementary : ∀ k : Nat, n ≤ n + k
structure Package where
  weight : Nat
structure Record extends Package, Certified 2 where
  extra : True
def good : Audited 3 := sorry
def other : Named 3 := sorry
def full : Sufficient 3 := sorry
def combined : Combination 3 := sorry
def mixed : Record := sorry
structure Job where
  id : Nat
def Job.ready (j : Job) : Bool := j.id == 1
def Job.Entry (j : Job) : Type := Fin j.id
structure Box where
  inside : Job
class Queue where
  front? : Nat → Option Job
class Processing (q : Queue) where
  nonempty : ∀ n : Nat, (q.front? n).isSome
structure Container where
  marker : Bool
structure DataSource where
  fetch : Nat → Container
def Container.isSome (_ : Container) : Type := Nat
def hasJob (b : Box) : b.1.ready := sorry
def fieldProof (b : Box) : b.inside.ready := sorry
def first (b : Box) : b.1.Entry := sorry
def second (b : Box) : b.inside.Entry := sorry
def usingJobs (q : Queue) : Processing q := sorry
def nextJob (q : Queue) : (q.front? 1).isSome := sorry
def stored (q : DataSource) : (q.fetch 1).isSome := sorry
"""
INHERITED_PROOFS = [
    [1, 2],
    [3, 4],
    [5, 6],
    [7, 8],
    [9, 9],
    [10, 11],
    [16, 16],
    [17, 17],
    [18, 18],
    [19, 19],
    [29, 30],
    [36, 36],
    [37, 37],
    [40, 40],
    [41, 41],
]
INHERITED_DATA = [(20, 23), (38, 36), (39, 42), (42, 53)]


ADJACENT = """structure Ticket where
  valid : True
  price : Nat → Nat
def localFare : Ticket where valid := by { trivial }; price n := sorry
def expressFare : Ticket where valid := by { trivial }; price := fun _ => sorry
def typedFare : Ticket where valid := by { trivial }; price (m : Nat) := sorry
def street : Ticket := { valid := by have proofLabel445 : ∀ n : Nat, n = n := fun _ => rfl; exact sorry, price m := sorry }
def localTrip : Ticket where
  valid := by have proofLabel445 : ∀ n : Nat, n = n := fun _ => rfl; exact sorry
  price m := sorry
"""
ADJACENT_DATA = [(4, 66), (5, 75), (6, 74), (7, 117), (10, 14)]


class RecordFieldTests(unittest.TestCase):
    def test_record_tactics_end_at_fields_including_methods(self):
        report = assess({"Methods.lean": ADJACENT})
        self.assertEqual(holes(report), ADJACENT_DATA)
        changed = ADJACENT.replace(
            "have proofLabel445 : ∀ n : Nat, n = n := fun _ => rfl; exact sorry", "trivial"
        )
        current = assess({"Methods.lean": changed}, baseline=report)
        self.assertEqual(report["score"], current["score"])
        self.assertEqual(current["comparison"]["new"], 0)
        self.assertEqual(current["comparison"]["resolved"], 0)
        for kind in ("text", "markdown", "json", "html", "sarif"):
            self.assertNotIn("proofLabel445", render(report, kind))

    @unittest.skipUnless(shutil.which("lean"), "Lean required for semantic comparison")
    def test_compiler_confirms_adjacent_record_methods(self):
        checked = subprocess.run(
            ["lean", "--stdin"], input=ADJACENT, text=True, capture_output=True, timeout=45
        )
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        result = cli("-", "-f", "json", "--trusted-lean", text=ADJACENT)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(holes(report), ADJACENT_DATA)
        self.assertNotIn("proofLabel445", result.stdout)

    def test_inherited_proofs_and_chained_projections(self):
        baseline = assess({"Queue.lean": INHERITANCE})
        self.assertEqual(baseline["files"][0]["proof_ranges"], INHERITED_PROOFS)
        self.assertEqual(holes(baseline), INHERITED_DATA)
        lines = INHERITANCE.splitlines()
        for first, last in INHERITED_PROOFS:
            if first == last:
                lines[first - 1] = lines[first - 1].replace(
                    "sorry", "by have proofChain774 : True := trivial; exact sorry"
                )
        edited = assess({"Queue.lean": "\n".join(lines)}, baseline=baseline)
        self.assertEqual(edited["score"], baseline["score"])
        self.assertNotIn("proofChain774", json.dumps(edited))
        self.assertEqual(edited["comparison"]["new"], 0)
        self.assertEqual(edited["comparison"]["resolved"], 0)

    @unittest.skipUnless(shutil.which("lean"), "Lean required for semantic comparison")
    def test_kernel_confirms_the_inheritance_and_projection_examples(self):
        checked = subprocess.run(
            ["lean", "--stdin"], input=INHERITANCE, text=True, capture_output=True, timeout=45
        )
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        result = cli("-", "-f", "json", "--trusted-lean", text=INHERITANCE)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["files"][0]["proof_ranges"], INHERITED_PROOFS)
        self.assertEqual(holes(report), INHERITED_DATA)
        self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))

    def test_assignments_in_field_types_are_separate_from_defaults(self):
        report = assess({"LocalTypes.lean": LOCAL_TYPES})
        self.assertEqual(report["files"][0]["proof_ranges"], [[6, 7], [8, 8]])
        self.assertEqual(holes(report), [(4, 33), (5, 35)])

    @unittest.skipUnless(shutil.which("lean"), "Lean required for semantic comparison")
    def test_kernel_metadata_includes_data_and_evidence_types(self):
        result = cli("-", "-f", "json", "--trusted-lean", text=LOCAL_TYPES)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["files"][0]["proof_ranges"], [[6, 7], [8, 8]])
        self.assertEqual(holes(report), [(4, 33), (5, 35)])
        self.assertEqual(report["files"][0]["compiler"]["classified_units"], 2)
        self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))

    def test_comments_do_not_change_the_field_order_or_locations(self):
        result = assess({"Info.lean": DOCUMENTED})
        self.assertEqual(holes(result), [(7, 12), (8, 9), (10, 22), (11, 19)])
        self.assertNotIn("proofBranch749", json.dumps(result))
        self.assertFalse(result["files"][0]["proof_ranges"])

    @unittest.skipUnless(shutil.which("lean"), "Lean required for semantic comparison")
    def test_doc_comments_with_the_compiler(self):
        result = cli("-", "-f", "json", "--trusted-lean", text=DOCUMENTED)
        self.assertEqual(result.returncode, 0, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(holes(report), [(7, 12), (8, 9), (10, 22), (11, 19)])
        self.assertNotIn("proofBranch749", result.stdout)
        self.assertFalse(any(d["rule"] == "COR006" for d in report["findings"]))

    def verify(self, report, text):
        self.assertEqual(holes(report), unfinished(text))
        self.assertEqual(report["files"][0]["proof_ranges"], RANGES)
        for kind in ("json", "text", "html", "markdown", "sarif"):
            with self.subTest(kind=kind):
                self.assertNotIn("proofBranch749", render(report, kind))

    def test_fields_preserve_each_program_and_exclude_the_entire_tactic(self):
        earlier = assess({"Delivery.lean": SHORT})
        later = assess({"Delivery.lean": MIXED}, baseline=earlier)
        self.verify(earlier, SHORT)
        self.verify(later, MIXED)
        self.assertEqual(earlier["score"], later["score"])
        self.assertEqual(later["comparison"]["new"], 0)
        self.assertEqual(later["comparison"]["resolved"], 0)

    @unittest.skipUnless(shutil.which("lean"), "Lean required for semantic comparison")
    def test_compiler_fields(self):
        results = []
        for text in (SHORT, MIXED):
            check = subprocess.run(
                ["lean", "--stdin"], input=text, text=True, capture_output=True, timeout=45
            )
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            result = cli("-", "-f", "json", "--trusted-lean", text=text)
            self.assertEqual(result.returncode, 0, result.stderr)
            report = json.loads(result.stdout)
            self.verify(report, text)
            results.append(report)
        self.assertEqual(results[0]["score"], results[1]["score"])
        self.assertEqual(*[[f["fingerprint"] for f in r["findings"]] for r in results])

    def test_a_data_default_alone_fails_the_gate_despite_the_outer_boolean(self):
        result = cli("-", "-f", "json", "--fail-on", "error", text=MIXED.split("def message")[0])
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(holes(json.loads(result.stdout)), [(5, 23)])

    def test_imported_fields_and_named_constructor(self):
        catalog = """namespace Receipts
structure Batch where
  issue ::
    active : Bool
    accepted : active = true
end Receipts
"""
        client = """import Catalog
open Receipts
example (b : Batch) : b.active := sorry
def a : Batch := Batch.issue sorry sorry
def b : Batch := .issue (accepted := sorry) (active := sorry)
def c : Batch := { active := true, accepted := by have proofBranch749 : True := trivial; exact sorry }
"""
        report = assess({"Catalog.lean": catalog, "Client.lean": client})
        self.assertEqual(report["summary"]["proofs_excluded"], 1)
        self.assertEqual([i for i, _ in holes(report)], [4, 5])
        self.assertNotIn("proofBranch749", json.dumps(report))

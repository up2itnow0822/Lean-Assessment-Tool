"""An imported argument can be evidence even under ordinary dot notation."""

import shutil
import unittest

from lean_assess.engine import assess

from .test_assertions import evaluate
from .test_direct_inputs import assert_inputs, errors
from .test_recursive_blocks import source

SHELVES = """open Std
def stock : HashMap Nat Nat := (∅ : HashMap Nat Nat).insert 3 21
def ids : TreeSet Nat := (∅ : TreeSet Nat).insert 3
def data : Nat := Std.HashMap.get stock % ?p
def another : Nat := HashMap.getKey stock % ?p
def stored : Nat := stock.get % ?p + %
def readOf (m : HashMap Nat Nat) := m.get (h := ?p) (a := %)
def readFrom (m : HashMap Nat Nat) :=
  let n : HashMap Nat Nat := m
  n.get % ?p
def smallest : Nat := ids.min ?p + %
def indexed := TreeSet.atIdx ids % ?p
def alias := @Std.HashMap.get
def viaAlias := alias stock % ?p + %
def alsoOpen : Nat := (ids : Std.TreeSet Nat).max ?p + %
def other := let stock := Nat.succ; stock % + %
"""

BROAD = "import Std\n"
NARROW = "import Std.Data.HashMap.Basic\nimport Std.Data.TreeSet.Basic\n"
CONVERSION = """def quoted := Std.Http.Internal.quoteCore % ?p
def unpacked := Std.Http.Internal.ofAsciiBytes % ?p
"""
CALL = "def test (m : Std.HashMap Nat Nat) := Std.HashMap.get m 3 sorry\n"


class ImportedInputs(unittest.TestCase):
    def test_visible_inputs(self):
        for template in (BROAD + SHELVES, NARROW + SHELVES, BROAD + CONVERSION):
            with self.subTest(imports=template.splitlines()[:2]):
                assert_inputs(self, source, template, template.count("%"), template.count("?p"))

    def test_import_graph(self):
        for header, visible in (
            ("", False),
            ("import Std.Data.TreeMap", True),
            ("import Std.Data.TreeMap.Basic", False),
            ("import Std.Data.HashMap", True),
            ("import Std.Data.HashMap.Basic", True),
            ("import Std.Data", True),
            ("import «Std».Data.HashMap", True),
            ("import «Std.Data».HashMap", False),
            ("import Std.Http.Internal.String", False),
            ("import Std", True),
        ):
            with self.subTest(header=header):
                result = source(header + "\n" + CALL)
                self.assertEqual(len(errors(result)), int(not visible))

    def test_forwarding(self):
        for header, visible in (
            ("module\nimport Std", False),
            ("module\npublic import Std", True),
            ("import Std", True),
            ("import Std.Data.TreeMap", True),
            ("import Std.Data.TreeMap.Basic", False),
        ):
            with self.subTest(header=header):
                result = assess(
                    {"A.lean": header + "\n", "B.lean": "import A\n", "C.lean": "import B\n" + CALL}
                )
                self.assertEqual(len(errors(result)), int(not visible))

    def test_project_module_hides_library(self):
        # A project can provide an entirely different module at the same path.
        result = assess({"Std.lean": "def other := 1\n", "Main.lean": BROAD + CALL})
        self.assertEqual(len(errors(result)), 1)

    def test_nearer_data(self):
        program = (
            BROAD
            + """namespace Work
def Std.HashMap.get (n k m : Nat) := n + k + m
def a := Std.HashMap.get 0 0 sorry
def b (m : _root_.Std.HashMap Nat Nat) := _root_.Std.HashMap.get m 0 sorry
end Work
"""
        )
        self.assertEqual(errors(source(program)), [(4, 30)])

    def test_receiver_keeps_defining_scope(self):
        files = {
            "Stock.lean": "import Std\nopen Std\ndef stock : HashMap Nat Nat := ∅\n",
            "Read.lean": "import Stock\ndef checkStock := stock.get sorry sorry\n",
        }
        self.assertEqual(errors(assess(files)), [(2, 29)])

    @unittest.skipUnless(shutil.which("lean"), "requires the pinned Lean toolchain")
    def test_known_positions_with_lean(self):
        template = BROAD + SHELVES + CONVERSION
        assert_inputs(self, evaluate, template, template.count("%"), template.count("?p"))


DECISION = """def raw {c} [Decidable c] (ok : c → Nat) : Nat := ok ?p + %
def explicit (c : Prop) [Decidable c] (ok : c → Nat) : Nat := ok ?p + %
def typed {c} [inst : Decidable c] (ok : c → Nat) : Nat := ok ?p + %
def inferred [Decidable c] (ok : c → Nat) : Nat := ok ?p + %
section
variable {v : Prop}
def inherited {v} [Decidable v] (ok : v → Nat) : Nat := ok ?p + %
end
namespace Shop
class Decidable (a : Type) where
  qty : a
def normal {a} [Decidable a] (ok : a → Nat) : Nat := ok % + %
end Shop
"""


class DecisionInputs(unittest.TestCase):
    def test_inferred_proposition(self):
        assert_inputs(self, source, DECISION, 7, 5)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_inferred_compiler(self):
        assert_inputs(self, evaluate, DECISION, 7, 5)

    def test_selected_class_input(self):
        # The declaration comes from another selected file, as it does
        # in a project scan of Init itself. Only its parameter type differs.
        for arg, count in (("Prop", 1), ("Type", 2)):
            with self.subTest(arg=arg):
                files = {
                    "Library.lean": f"class Decidable (x : {arg}) where\n  known : Bool\n",
                    "Client.lean": "import Library\ndef apply {x} [Decidable x] (ok : x → Nat) := ok sorry + sorry\n",
                }
                result = assess(files)
                self.assertEqual(len(errors(result)), count)

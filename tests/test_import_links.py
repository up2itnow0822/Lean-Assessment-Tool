"""Keep nearer imports from becoming links to unrelated local names."""

import shutil
import unittest

from lean_assess.compiler import elaborate
from lean_assess.engine import assess, assess_programs
from lean_assess.library import LIBRARY
from lean_assess.model import Source
from lean_assess.policy import Policy
from lean_assess.proofs import project
from lean_assess.resolution import PUBLIC_NAMES

LOCAL = """namespace Local
def length (_ : String) := 81
def size (_ : Array Nat) := 120
def abs (_ : Int) := 19
def succ (_ : Nat) := 10
def table := 14
end Local

namespace String
open Local
def sizeOfWord (word : String) := length word
def explicit (word : String) := Local.length word
def inner (word : String) := open Local in length word
def innerAlias (word : String) := Local.length word + length word
end String
namespace Nat
open Local
def later (n : Nat) := succ n
end Nat
namespace Array
open Local
def width (xs : Array Nat) := size xs
end Array
namespace Int
open Local
def magnitude (n : Int) := abs n
end Int

open Local in
def outside (word : String) := length word
#guard String.sizeOfWord "a" == 1
#guard String.explicit "a" == 81
#guard String.inner "a" == 1
#guard String.innerAlias "a" == 82
#guard Nat.later 3 == 4
#guard Array.width #[5] == 1
#guard Int.magnitude (-3) == 19
#guard outside "a" == 81
"""

TYPES = """namespace Bonus
abbrev RefInfo := Nat
abbrev ModuleRefs := Nat
def bad := 0
end Bonus
namespace Lean.Lsp.RefInfo
open Bonus
def echo (x : RefInfo) : RefInfo := x
def echoExplicit (x : Bonus.RefInfo) := x
def echoLocal (x : Bonus.ModuleRefs) := x
def echoBody (x : Lean.Lsp.RefInfo) := (x : RefInfo)
def echoShown (x : Lean.Lsp.RefInfo) := open Bonus in show RefInfo from x
def echoMethod (x : RefInfo) := echo x
def echoProof (x : RefInfo) := let _unused := (sorry : x = x); echo x
end Lean.Lsp.RefInfo
namespace Lean.Lsp.ModuleRefs
open Bonus
def ping (x : ModuleRefs) : ModuleRefs := x
def use (x : Lean.Lsp.ModuleRefs) := (x : ModuleRefs)
def newUse (x : Bonus.RefInfo) := x
end Lean.Lsp.ModuleRefs
open Bonus in
def own (x : RefInfo) := x
#guard own 3 == 3
"""
IMPORTED = "import Lean.Data.Lsp.Internal\n" + TYPES
NO_IMPORT = TYPES.replace("Lean.Lsp.RefInfo)", "Bonus.RefInfo)").replace(
    "Lean.Lsp.ModuleRefs)", "Bonus.ModuleRefs)"
)

EXPECTED = {
    "String.explicit": ["Local.length"],
    "String.innerAlias": ["Local.length"],
    "Int.magnitude": ["Local.abs"],
    "outside": ["Local.length"],
}
NEARER = {
    "Lean.Lsp.RefInfo.echoExplicit": ["Bonus.RefInfo"],
    "Lean.Lsp.RefInfo.echoLocal": ["Bonus.ModuleRefs"],
    "Lean.Lsp.RefInfo.echoMethod": ["Lean.Lsp.RefInfo.echo"],
    "Lean.Lsp.RefInfo.echoProof": ["Lean.Lsp.RefInfo.echo"],
    "Lean.Lsp.ModuleRefs.newUse": ["Bonus.RefInfo"],
    "own": ["Bonus.RefInfo"],
}
FALLBACK = {
    **NEARER,
    "Lean.Lsp.RefInfo.echo": ["Bonus.RefInfo"],
    "Lean.Lsp.RefInfo.echoBody": ["Bonus.RefInfo"],
    "Lean.Lsp.RefInfo.echoShown": ["Bonus.RefInfo"],
    "Lean.Lsp.RefInfo.echoMethod": ["Bonus.RefInfo", "Lean.Lsp.RefInfo.echo"],
    "Lean.Lsp.RefInfo.echoProof": ["Bonus.RefInfo", "Lean.Lsp.RefInfo.echo"],
    "Lean.Lsp.ModuleRefs.ping": ["Bonus.ModuleRefs"],
    "Lean.Lsp.ModuleRefs.use": ["Bonus.ModuleRefs"],
}


def linked(report):
    return {
        u["name"]: u["references"]
        for f in report["files"]
        for u in f["declarations"]
        if u["references"]
    }


class ImportLinks(unittest.TestCase):
    def check(self, reader):
        for text, expected in ((LOCAL, EXPECTED), (IMPORTED, NEARER), (NO_IMPORT, FALLBACK)):
            with self.subTest(first=text.splitlines()[0]):
                report = reader(text)
                self.assertEqual(linked(report), expected)
                self.assertFalse(report["summary"].get("unconfirmed_checks"))
                self.assertFalse([d for d in report["findings"] if d["severity"] == "error"])

    def test_offline(self):
        self.check(lambda text: assess({"Use.lean": text}))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_checked(self):
        def read(text):
            src = Source("Use.lean", text)
            semantic = elaborate(src)
            if text == LOCAL:
                # An empty marker rules out a same-file link. The bridge
                # should never serialize unrelated imported names.
                start = text.index("length word")
                self.assertEqual(semantic.file_references[start, start + 6], "")
                self.assertNotIn("String.length", semantic.file_references.values())
            return assess_programs([project(src, semantic)], Policy(), None)

        self.check(read)

    def test_transitive_import(self):
        for header, expected in (("public import", NEARER), ("import", FALLBACK)):
            with self.subTest(header):
                text = IMPORTED.replace("Lean.Data.Lsp.Internal", "Model")
                report = assess(
                    {
                        "Model.lean": f"module\n{header} Lean.Data.Lsp.Internal\n",
                        "Use.lean": text,
                    }
                )
                self.assertEqual(linked(report), expected)

    def test_toolchain_types_have_providers(self):
        names = {name for name in PUBLIC_NAMES if "." in name}
        self.assertTrue(names)
        self.assertLessEqual(names, LIBRARY.symbols.keys())

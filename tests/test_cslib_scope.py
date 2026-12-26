"""Behavioral checks for the pinned interface and user-defined replacements."""

from __future__ import annotations

import hashlib
import json
import unittest
from pathlib import Path

from lean_assess.bundled import packaged
from lean_assess.engine import assess
from lean_assess.names import Arity
from tests.test_signature_order import locations, references

SCOPE = Path(__file__).parents[1] / "lean_assess" / "cslib-scope.txt"
MODULE = "Cslib.Logics.Modal.Semantics"
DEFS = "Cslib.Foundations.Logic.InferenceSystem.Defs"
EXT = "Cslib.Foundations.Semantics.LTS.Notation"
OPEN = "open scoped Cslib.Logic.InferenceSystem Cslib.Logic.Modal\n"
MATH = "⇓Modal[scene,point ⊨ condition]"
PROOF = f"example : {MATH} := by sorry\n"
DATA = "example : ⇓path := by sorry\n"


def ordered_signatures():
    _, *rows = map(json.loads, SCOPE.read_text(encoding="utf-8").splitlines())
    return [sig for row in rows for sig in row[2] if sig[-1]]


def holes(source: str, modules: dict[str, str] | None = None):
    report = assess({"Client.lean": source, **(modules or {})})
    return [
        d["line"]
        for d in report["findings"]
        if d["path"] == "Client.lean" and d["rule"] == "COR001"
    ]


class CSLibScope(unittest.TestCase):
    def test_packaged_interface(self):
        self.assertEqual(
            hashlib.sha256(SCOPE.read_bytes()).hexdigest(),
            "e42cfa9e36d4d69fe6a081ad8ee0a4f310afe937df83e907ba7a34882dbf73c9",
        )
        header, *rows = map(json.loads, SCOPE.read_text(encoding="utf-8").splitlines())
        self.assertEqual(header[::2], ["cslib-4.38.0-rc2", 351])
        keys = [k for k, *_ in rows]
        self.assertEqual(len(set(keys)), 351)
        self.assertTrue(all(k == "Cslib" or k.startswith("Cslib/") for k in keys))
        self.assertTrue(all(packaged(k) for k in keys))
        self.assertIsNone(packaged("CslibTests/Reduction"))

    def test_program_and_proof_inputs(self):
        ordered = ordered_signatures()
        self.assertEqual(len(ordered), 463)
        mixed = [sig for sig in ordered if any(p[1] for p in sig[-1])]
        self.assertEqual(len(mixed), 52)
        self.assertEqual(sum(not p[2] for sig in mixed for p in sig[-1]), 143)

    def test_proof_dependencies(self):
        names = {
            s[0]
            for s in ordered_signatures()
            if any(p[1] for p in s[-1]) and any(p[6] for p in s[-1])
        }
        self.assertEqual(len(names), 51)

    def test_default_information(self):
        ordered = ordered_signatures()
        flags = [p[5] for sig in ordered for p in sig[-1] if not p[2]]
        self.assertEqual(len(flags), 842)
        self.assertEqual(sum(v is True for v in flags), 7)
        self.assertTrue(all(isinstance(v, bool) for v in flags))

    def test_outer_result_types(self):
        def exported(module, name):
            item = packaged("Cslib/" + module)
            if item is None:
                self.fail(module)
            return item.names.public["Cslib." + name]

        for path, name in (
            ("Computability/Circuit/Program", "Circuits.Program.gateEquiv"),
            ("Computability/Encoding/Basic", "Encoding.encProd"),
            ("Foundations/Data/DecidableEqZero", "DecidableEqZero"),
        ):
            self.assertEqual(exported(path, name).receiver_type, "", name)
        path = "Computability/Distributed/FLP/Algorithm"
        self.assertEqual(exported(path, "FLP.Message.msg").receiver_type, "_root_.Sum")
        for path, name, alias in (
            ("Computability/QueryComplexity/Defs", "QueryComplexity.PartialAssignment", ""),
            ("Computability/URM/Defs", "URM.Program", "_root_.List"),
            (
                "Logics/Propositional/NaturalDeduction/Basic",
                "Logic.PL.NaturalDeduction.Sequent",
                "_root_.Prod",
            ),
        ):
            self.assertEqual(exported(path, name).alias_of, alias, name)

    def test_unknown_outer_operator_preserves_the_constant(self):
        # Neither Ticket.cost nor Prod.cost is the owner of schedule.cost.
        client = """structure Ticket where
  regular : Nat

structure RateMap (α β : Type) where
  cost : Nat

infix:25 " ≃ " => RateMap
def Ticket.cost (ticket : Ticket) := ticket.regular
def Prod.cost (_ : Ticket × Ticket) := 0

namespace Fare
def schedule : Ticket ≃ Ticket × Ticket := ⟨7⟩
instance : Inhabited Nat where
  default := schedule.cost
def charge := schedule.cost
end Fare
"""
        links = references(assess({"Client.lean": client}))
        self.assertEqual(links["<instance>"], ["Fare.schedule"])
        self.assertEqual(links["Fare.charge"], ["Fare.schedule"])

    def test_imported_pair_and_its_fields_select_different_methods(self):
        module = "Cslib.Algorithms.Lean.Query.Sort.Merge.Defs"
        item = packaged(module.replace(".", "/"))
        if item is None:
            self.fail(module)
        split = item.names.public["List.split"]
        self.assertEqual(split.receiver_type, "_root_.Prod")
        self.assertEqual([c.receiver_type for c in split.components], ["_root_.List"] * 2)
        self.assertEqual([p.name for p in split.inputs if p.receiver], ["xs"])

        client = f"""import {module}
def Prod.invoice (_ : List Nat × List Nat) (n : Nat) (_ : True) := n
def List.invoice (_ : List Nat) (_ : True) (n : Nat) := n
def totals := List.split [3, 4]
"""
        for term in ("totals", "(List.split [4, 5])", "([3].split)", "(List.split [2]).1"):
            call = f"def price := {term}.invoice (by exact sorry) (by exact sorry)"
            report = assess({"Client.lean": client + call + "\n"})
            pair = not term.endswith(".1")
            pos = call.index("sorry") if pair else call.rindex("sorry")
            self.assertEqual(locations(report), [(5, pos + 1)], term)
            self.assertEqual(report["summary"]["uncertain_regions"], 0, term)
            method = "Prod.invoice" if pair else "List.invoice"
            self.assertIn(method, references(report)["price"], term)

    def test_projected_transition_results(self):
        # Both structures use the same seven projections from their transition.
        path = "Cslib/Computability/Distributed/Consistency/"
        for module, owner in (("Trajectory", "Trajectory"), ("Execution", "ConcreteExecution")):
            item = packaged(path + module)
            if item is None:
                self.fail(module)
            for field in ("op", "post", "pre", "proc", "rcv", "rval", "snd"):
                name = f"Cslib.DistributedConsistency.{owner}.{field}"
                result = item.names.public[name]
                expected = "Set" if field == "snd" else "_root_.Option"
                self.assertEqual(result.receiver_type, expected, name)
                self.assertEqual(result.arity, Arity(2, 2), name)

    def test_multiset_insertion_does_not_return_a_list(self):
        module = packaged("Cslib/Logics/LinearLogic/CLL/Basic")
        if module is None:
            self.fail("CLL.Basic")
        fill = module.names.public["Cslib.Logic.CLL.Sequent.Context.fill"]
        self.assertEqual(fill.receiver_type, "")

    def test_structure_aliases(self):
        # The two CLL subtypes package an inductive value in Type and a proof.
        cll = "Cslib/Logics/LinearLogic/CLL/"
        subtype = {"val": False, "property": True}
        for path, name, expected in (
            (DEFS.replace(".", "/"), "HasInferenceSystem", {"derivation": False}),
            (cll + "CutElimination", "CLL.CutFreeProof", subtype),
            (cll + "MLL", "CLL.MLL.Proof", subtype),
            (
                "Cslib/Logics/Modal/Unimodal/Basic",
                "Modal.Unimodal.Model",
                {"toFrame": False, "r": False, "v": False},
            ),
        ):
            item = packaged(path)
            if item is None:
                self.fail(path)
            shape = item.names.public["Cslib.Logic." + name].shape
            if shape is None:
                self.fail(name)
            self.assertEqual(dict(shape.fields), expected, name)

    def test_inherited_receiver_in_public_interface(self):
        machine = packaged("Cslib/Computability/Machines/Turing/MultiTape/Deterministic")
        if machine is None:
            self.fail("Missing deterministic machine interface")
        layout = machine.names.public["Turing.MultiTapeTM"].shape
        if layout is None:
            self.fail("Missing fields of MultiTapeTM")
        self.assertIs(dict(layout.fields)["deterministic"], True)
        self.assertIs(dict(layout.fields)["Tr"], False)

    def test_functions_returning_data(self):
        # Only the terminating result determines whether a function is a proof.
        algorithm = packaged("Cslib/Computability/Distributed/FLP/Algorithm")
        module = packaged("Cslib/Computability/Machines/Turing/MultiTape/Nondeterministic")
        if algorithm is None or module is None:
            self.fail("Missing algorithm interfaces")
        for item, label, keys in (
            (algorithm, "Cslib.FLP.State", ["proc"]),
            (module, "Turing.MultiTapeNTM.Adapter", ["read", "action"]),
        ):
            shape = item.names.public[label].shape
            if shape is None:
                self.fail("Missing fields of " + label)
            for key in keys:
                self.assertIs(dict(shape.fields)[key], False)
        for operation in ("stepHom", "runningStepHom"):
            sig = module.names.public["Turing.MultiTapeNTM.Follows." + operation]
            args = {p.name: p.proof for p in sig.inputs}
            self.assertIs(args["f"], False)
            self.assertIs(args["hread"], True)

    def test_bundled_dependencies(self):
        deps = {(s[0], p[0]): p[6] for s in ordered_signatures() for p in s[-1] if p[6]}
        self.assertEqual(len({name for name, _ in deps}), 386)
        self.assertEqual(deps[("Cslib.WordRAM.State.init", "hlen")], ["input", "w"])
        module = packaged("Cslib/Computability/Machines/WordRAM/Defs")
        if module is None:
            self.fail("WordRAM definitions are absent from the package")
        state = module.names.public["Cslib.WordRAM.State.init"]
        self.assertEqual(state.inputs[-1].depends_on, ("input", "w"))

    def test_longer_signatures_preserve_the_original_parameters(self):
        module = packaged("Cslib/Foundations/RelationAlgebra/Basic")
        if module is None:
            self.fail("The module is absent from the package")
        inputs = module.names.public["Cslib.RelationAlgebra.ofTarski"].inputs
        self.assertEqual(len(inputs), 16)
        self.assertEqual([v.name for v in inputs if v.implicit], ["α", "_", "_", "_", "_", "_"])
        self.assertTrue(all(v.proof for v in inputs if not v.implicit))
        module = packaged("Cslib/Logics/LinearLogic/CLL/MLL")
        if module is None:
            self.fail("The module is absent from the package")
        for owner in ("Proposition", "Proof"):
            name = f"Cslib.Logic.CLL.{owner}.IsMLL.rec"
            values = module.names.public[name].inputs
            self.assertEqual([v.name for v in values if v.generalized], ["Atom"])
            self.assertEqual([v.name for v in values if v.proof], ["h"])

    def test_partial_wordram_initializers(self):
        source = """import Cslib.Computability.Machines.WordRAM.Defs

def empty :=
  let init := Cslib.WordRAM.Data.init (w := 8) (r := 2) (input := [])
  init (by let _proofReceipt := 3; exact sorry)

def memory :=
  let init := Cslib.WordRAM.State.init (w := 8) (r := 2)
  init (by exact sorry) (by let _proofReceipt := 3; exact sorry)
"""
        report = assess({"Client.lean": source})
        self.assertEqual(holes(source), [9])
        self.assertEqual(report["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_proofReceipt", json.dumps(report))

    def test_captured_parameters_and_shadowing(self):
        # The outer program, system and mapping are additional explicit
        # inputs. Functional declares its own system under the same name.
        for module, name, arity in (
            ("Computability/URM/Execution", "URM.Steps", 3),
            ("Foundations/Semantics/Frame/LTS", "LTS.toFrame", 1),
            ("Logics/HML/Basic", "Logic.Modal.propositions", 1),
            ("Foundations/Semantics/LTS/Basic", "LTS.Functional", 1),
        ):
            with self.subTest(name=name):
                item = packaged("Cslib/" + module)
                if item is None:
                    self.fail(f"Missing CSLib module {module}")
                self.assertEqual(item.names.public["Cslib." + name].arity, Arity(arity, arity))

    def test_history_needs_both_an_execution_and_its_evidence(self):
        source = """import Cslib.Computability.Distributed.Consistency.Execution
def view :=
  Cslib.DistributedConsistency.ConcreteExecution.history
    (by exact sorry) (by let _checkHistory := 1; exact sorry)
"""
        result = assess({"History.lean": source})
        errors = [
            (row["line"], row["column"], row["rule"])
            for row in result["findings"]
            if row["severity"] == "error"
        ]
        self.assertEqual(errors, [(4, 15, "COR001")])
        self.assertEqual(result["summary"]["uncertain_regions"], 0)
        self.assertNotIn("_checkHistory", json.dumps(result))

    def test_a_whole_application_is_required(self):
        source = f"import {MODULE}\n" + OPEN
        for typ, expected in [
            (MATH, []),
            ("¬" + MATH, []),
            (MATH + " ↔ " + MATH, []),
            ("(⇓Modal[scene,point ⊨ (f ⟨1, 2⟩)])", []),
            ("⇓Modal[scene,point]", [3]),
            ("⇓Modal[scene,point ⊨ condition] next", [3]),
            ("⇓(step 5)", [3]),
            ("newKind " + MATH, [3]),
            ("⇓5", [3]),
            ("⇓result", [3]),
        ]:
            with self.subTest(typ=typ):
                self.assertEqual(holes(source + f"example : {typ} := by sorry\n"), expected)

    def test_missing_closed_or_overridden(self):
        source = f"import {MODULE}\n"
        self.assertEqual(holes(OPEN + PROOF), [2])
        self.assertEqual(holes(source + PROOF), [2])
        self.assertEqual(holes(source + OPEN + PROOF + DATA), [4])
        source += OPEN + PROOF + DATA
        for key in (MODULE, DEFS):
            path = key.replace(".", "/") + ".lean"
            modules = {path: "abbrev LocalVersion := Nat\n"}
            self.assertEqual(holes(source, modules), [3, 4])
            modules["src/" + path] = "abbrev OtherVersion := Unit\n"
            self.assertEqual(holes(source, modules), [3, 4])

    def test_local_notation_wins_over_the_pinned_interpretation(self):
        source = f"import {MODULE}\n" + OPEN
        source += 'local prefix:max "⇓" => List\n'
        self.assertEqual(holes(source + PROOF), [4])
        custom = f"import {MODULE}\n" + OPEN + 'local prefix:max "¬" => List\n'
        self.assertEqual(holes(custom + f"example : ¬{MATH} := sorry\n"), [4])

    def test_partial_library_uses_selected_dependency_even_if_its_path_sorts_last(self):
        module = DEFS.replace(".", "/") + ".lean"
        extra = {module: "def LocalOnly (n : Nat) : Prop := 2 < n\n"}
        source = f"import {MODULE}\nexample : LocalOnly 3 := sorry\n"
        self.assertEqual(holes(source), [2])
        self.assertEqual(holes(source, extra), [])
        self.assertEqual(holes(source, {"z.lean": extra[module]}), [2])

    def test_competing_system_stops_exclusion_only_in_its_scope(self):
        header = (
            f"import {MODULE}\nopen Cslib.Logic Cslib.Logic.Modal\nopen scoped InferenceSystem\n"
        )
        alternative = "instance : HasInferenceSystem (Judgement W t A) := ⟨fun _ => Nat⟩\n"
        code = header + PROOF + "section\nlocal " + alternative + PROOF + "end\n" + PROOF
        self.assertEqual(holes(code), [7])
        imported = "import Other\n" + OPEN + PROOF
        self.assertEqual(holes(imported, {"Other.lean": header + alternative}), [3])
        unrelated = alternative.replace("Judgement W t A", "Reading")
        self.assertEqual(holes(imported, {"Other.lean": header + unrelated}), [])
        self.assertEqual(holes(imported, {"Other.lean": header + "local " + alternative}), [])

    def test_numeric_derivation_uses_its_instance(self):
        source = f"import {DEFS}\nopen Cslib.Logic\nopen scoped InferenceSystem\n"
        statement = "example : ⇓27 := by sorry\n"
        self.assertEqual(holes(source + statement), [4])
        for result, expected in [("True", []), ("27 = 27", []), ("Nat", [5]), ("Unit", [5])]:
            with self.subTest(result=result):
                instance = f"instance : HasInferenceSystem Nat := ⟨fun _ => {result}⟩\n"
                self.assertEqual(holes(source + instance + statement), expected)

    def test_attributes_require_visible_provider_and_typed_relation(self):
        source = f"import {EXT}\nimport Cslib.Foundations.Relation.Attr\n"
        declarations = """namespace Schedule
@[lts track]
def step (n k m : Nat) : Prop := n + k = m
@[lts plus "ₚ"]
def alternate (n k m : Nat) : Prop := k + n = m
@[reduction_sys "η"]
def next (n m : Nat) : Prop := n + 1 = m
end Schedule
open Schedule
"""
        examples = """example : 1 [2]⭢ 3 := sorry
example : 1 [2]⭢ₚ 3 := sorry
example : 1 [[2]]↠ₚ 3 := sorry
example : 1 ⭢η 2 := sorry
example : track.Tr 1 2 3 := sorry
example : plus.Tr 1 2 3 := sorry
"""
        self.assertEqual(holes(source + declarations + examples), [])
        self.assertEqual(len(holes(declarations + examples)), 6)
        wrong = declarations.replace(": Prop :=", ": Type :=")
        self.assertEqual(len(holes(source + wrong + examples)), 6)
        missing = {EXT.replace(".", "/") + ".lean": "def dummy := 1\n"}
        self.assertEqual(len(holes(source + declarations + examples, missing)), 5)

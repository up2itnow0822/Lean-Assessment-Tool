"""A document is data, but its enclosing expression is still a program."""

import unittest

from lean_assess.engine import assess
from lean_assess.scoring import gate

TERM = (
    '#doc (let _unused : Nat := sorry; Genre.none) "Title" =>\n'
    "An observation.\n\n```\ndef printed := sorry\n```\n"
)


def report(text: str) -> dict:
    return assess({"Junction.lean": text})


def faults(result):
    return [(f["rule"], f["declaration"]) for f in result["findings"] if f["severity"] == "error"]


class DocumentResults(unittest.TestCase):
    def test_folding_a_quotation_cannot_establish_branch_equality(self):
        start = "def choose (pick : Bool) : Lean.MacroM (Lean.TSyntax `term) :=\n  "
        quote = '`(term| verso (.none) "Service"\n:::\nNorthbound.\n:::)'
        for keyword in ("if", "bif"):
            for left, right in ((quote, quote.replace("North", "South")), (quote, quote)):
                with self.subTest(keyword=keyword, right=right):
                    src = f"{start}{keyword} pick then {left} else {right}"
                    r = report(src)
                    self.assertNotIn("CON005", [f["rule"] for f in r["findings"]])
                    self.assertFalse(any("move_key" in f for f in r["findings"]))
            value = "`(term| true)"
            ordinary = f"{start}{keyword} pick then {value} else {value}"
            self.assertIn("CON005", [f["rule"] for f in report(ordinary)["findings"]])

    def test_valid_result_separators_keep_the_genre_inside_the_definition(self):
        for binding in (
            "let n := 1\n",
            "let n := 1\n  ",
            "let n := 1;\n",
            "let n := 1; let k := n\n",
            "let n := 1\n  let k := n\n",
            "let n := [" + "1, " * 170 + "2]\n",
            "let n := " + " + ".join(["2"] * 145) + "\n",
            "let n := 1 -- gap\n/- gap -/\n",
            "let n :=\n  (1 : Nat)\n",
            "let (n, m) := (1, 2)\n",
            "let rec next (x : Nat) : Nat := x + 1\n",
            "let n := Nat.succ <|\n  1\n",
            "let n := open Nat in succ 1\n",
            "let n : Option Nat := do\n    return 1\n",
            "\n  let n : Nat := by\n    exact 1\n  ",
            "let n := (\n  1)\n",
            "let n := if true then\n  1\nelse 2\n",
            "let n := match true with\n  | true => 1\n  | false => 2\n",
            "let n := have k := 2; k\n",
            "have n := 1;\n",
            "have n : True := by trivial\n",
            "\n  let n := 1;\n",
            "\n  let n :=\n    1\n  ",
        ):
            for scope in ("", "open Nat in\n", "open Nat in\nset_option pp.all true in\n"):
                with self.subTest(binding=binding, scope=scope):
                    prefix = "def page : VersoDoc .none := " + binding + scope
                    r = report(prefix + TERM)
                    self.assertEqual(faults(r), [("COR001", "page")])
                    self.assertFalse(gate(r, fail_on="error")["passed"])
                    self.assertFalse(any("move_key" in f for f in r["findings"]))
                    repaired = report(prefix + TERM.replace("sorry", "0", 1))
                    self.assertTrue(gate(repaired, fail_on="error")["passed"])

    def test_draft_in_place_of_a_separator_is_still_a_missing_value(self):
        term = '#doc (show Genre from sorry) "Title" =>\nNote.\n'
        for kind in ("let", "have"):
            for scope in ("", "open Nat in ", "set_option pp.all true in\n"):
                with self.subTest(kind=kind, scope=scope):
                    src = f"def page := {kind} n := 1 in " + scope + term
                    self.assertEqual(faults(report(src)), [("COR001", "page")])

    def test_completed_bindings_and_statements_allow_a_document_command(self):
        for body in (
            "1 in ",
            "let n := 1; n in ",
            "let n := 1; (n + 1) in ",
            "let n := (let k := 2; k); n\n",
            "let n := 1; n\n#guard_msgs in ",
            "let n := 1\n  n in ",
            "let n := 1\n  n\n",
            "let n := 1; n\nopen Nat in\n",
            "(let n := 1; n)\n",
            "by\n  let n := 1\n  exact n\n",
            "do\n  let n := 1\n",
            "do\n  let x ← pure 1\n  let n := x\n",
            "do\n  let n := 1\n  return n\n",
        ):
            with self.subTest(body=body):
                src = "def earlier := " + body
                r = report(src + TERM)
                self.assertEqual(faults(r), [])
                self.assertTrue(any("move_key" in f for f in r["findings"]))

    def test_proof_result_is_still_excluded(self):
        for part in ("let n := 1\n", "let n := 1;\n", "have h : True := trivial\n"):
            with self.subTest(part=part):
                src = "theorem clear : True := " + part
                src += "open Nat in\n(fun (_ : VersoDoc .none) => trivial) <| " + TERM
                r = report(src)
                self.assertEqual(r["summary"]["proofs_excluded"], 1)
                self.assertEqual(r["summary"]["units"], 0)
                self.assertEqual(r["findings"], [])

    def test_ordinary_scope_as_a_binding_result_keeps_the_value(self):
        for statement in ("let n := 1", "have n := 1", "let_fun n := 1"):
            for sep in ("\n", ";\n", "\n  "):
                for scope in ("open Nat in", "set_option pp.all true in"):
                    with self.subTest(statement=statement, sep=sep, scope=scope):
                        src = f"def size : Nat := {statement}{sep}{scope}\nsorry"
                        self.assertEqual(faults(report(src)), [("COR001", "size")])
                        self.assertEqual(faults(report(src.replace("sorry", "n"))), [])

    def test_finished_suffixes_do_not_consume_the_result(self):
        for binding in (
            "let n := [9][0]!",
            "have n := #[9][0]!",
            "let n := decl_name%",
            "let n : Nat := by\n    solve_by_elim*",
            "let n : Option Unit := do return",
            "let n : Option Unit := do\n    return",
        ):
            for sep in ("\n", "\n  ", ";\n"):
                with self.subTest(binding=binding, sep=sep):
                    start = f"def page (count : Nat) :=\n  {binding}{sep}"
                    for expr in (TERM, "open Nat in\nsorry", "set_option pp.all true in\n" + TERM):
                        r = report(start + expr)
                        self.assertEqual(faults(r), [("COR001", "page")])
                        self.assertFalse(gate(r, fail_on="error")["passed"])

    def test_deeper_scoped_bindings(self):
        for binding in ("let n := 1", "have n := 1", "let n := 1\n    let m := n"):
            for scope in ("open Nat in", "set_option pp.all true in"):
                with self.subTest(binding=binding, scope=scope):
                    prefix = "def page :=\n  " + binding + "\n    " + scope
                    self.assertEqual(faults(report(prefix + "\n    sorry")), [("COR001", "page")])
                    self.assertEqual(faults(report(prefix + "\n    " + TERM)), [("COR001", "page")])
                    # The scoped name is the result. The final page is a new command.
                    self.assertEqual(faults(report(prefix + " n\n" + TERM)), [])

    def test_required_prefixes_and_complete_results_remain_distinct(self):
        for binding in ("let n := !\n    false", "let n := 8 %\n    3", "let n := 1 *\n    2"):
            with self.subTest(binding=binding):
                src = "def page :=\n  " + binding + "\n  "
                self.assertEqual(faults(report(src + TERM)), [("COR001", "page")])
                self.assertEqual(faults(report(src + "n\n" + TERM)), [])

    def test_do_and_tactic_blocks_own_their_actions(self):
        for binding in (
            "let n : Option Unit := do\n  let k := 2",
            "let n : Option Nat := do\n  pure ()\n  return 1",
            "let n : Option Nat := do\n  let k ← pure 2\n  return k",
            "let n : Option Nat := do\n  let k := 2\n  return k",
            "let n : Option Nat := do\n  let k := 1; return k",
            "\n  let n : Nat := by\n    let k := 1\n    exact k",
            "\n  let n : Nat := by\n    have h : Nat := 1\n    exact h",
        ):
            with self.subTest(binding=binding):
                src = "def page := " + binding + "\n"
                self.assertEqual(faults(report(src + TERM)), [("COR001", "page")])
                self.assertEqual(faults(report(src + "open Nat in\nsorry")), [("COR001", "page")])
                self.assertEqual(faults(report(src + "n\n" + TERM)), [])

    def test_newline_before_infix_does_not_complete_the_binding(self):
        for init in (
            "1\n  + 2",
            "1\n  |> Nat.succ",
            "[1, 2]\n  |>.length",
            "2\n  * 3",
            "2\n  % 2",
            "[1]\n  ++ [2]",
            "true\n  && false",
            "let k := 1\n  k + 1",
        ):
            with self.subTest(init=init):
                src = "def page := let n := " + init + "\n"
                self.assertEqual(faults(report(src + TERM)), [("COR001", "page")])
                self.assertEqual(faults(report(src + "open Nat in\nsorry")), [("COR001", "page")])
                self.assertEqual(faults(report(src + "n\n" + TERM)), [])

    def test_low_precedence_results_end_before_the_next_command(self):
        for result in (
            "if n > 0 then n else 7",
            "bif true then n else 7",
            "match n with | x => x",
            "show Nat from n",
            "by exact n",
            "let k := n\n    k + 1",
            "have k := n\n    k + 1",
            "open Nat in n",
            "set_option pp.all true in n",
        ):
            with self.subTest(result=result):
                src = "def earlier :=\n  let n := 1\n    " + result + "\n"
                self.assertEqual(faults(report(src + TERM)), [])
                self.assertEqual(faults(report(src + "open Nat in\n" + TERM)), [])

    def test_document_after_last_tactic_on_a_shared_indent(self):
        src = "def page (count : Nat) :=\n  let n : Nat := by\n    solve_by_elim*\n    "
        self.assertEqual(faults(report(src + TERM)), [("COR001", "page")])
        self.assertEqual(faults(report(src + "open Nat in\n    " + TERM)), [("COR001", "page")])

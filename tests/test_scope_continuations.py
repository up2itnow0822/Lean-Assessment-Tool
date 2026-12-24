"""Lean accepts a local open at column one wherever the grammar expects an operand."""

import unittest

from lean_assess.engine import assess
from lean_assess.scoring import gate


def report(text: str) -> dict:
    return assess({"Layout.lean": text})


WRAPS = ("open Nat in", "set_option pp.all true in", "open Nat in\nset_option pp.all true in")


class ScopeContinuations(unittest.TestCase):
    def test_empty_wrapper_is_not_a_value(self):
        for wrap in WRAPS:
            for indent in ("", "  "):
                for following in ("", "\n#guard true", "\ndef another : Nat := 3"):
                    with self.subTest(wrapper=wrap, indent=indent, following=following):
                        text = "def first : Nat :=\n" + indent + wrap + following
                        r = report(text)
                        bad = [i["declaration"] for i in r["findings"] if i["rule"] == "COR005"]
                        self.assertEqual(bad, ["first"])
                        self.assertEqual(r["summary"]["units"], 1 + int("def " in following))

    def test_operand_after_infix(self):
        for op in ("+", "-", "*", "/", "%", "^", "|||", "&&&", "^^^", "<<<", ">>>"):
            for scope in WRAPS:
                with self.subTest(op=op, scope=scope):
                    start = f"def first : Nat := 1 {op}\n"
                    text = start + scope + "\n(sorry : Nat)\n"
                    r = report(text)
                    faults = [i["rule"] for i in r["findings"] if i["severity"] == "error"]
                    self.assertEqual(faults, ["COR001"])
                    fixed = report(text.replace("sorry", "2"))
                    self.assertFalse(any(i["severity"] == "error" for i in fixed["findings"]))
                    claim = "theorem p : True := (fun (_ : Nat) => trivial) <| "
                    proof = report(claim + text.split(":= ", 1)[1])
                    self.assertEqual(proof["summary"]["units"], 0)
                    self.assertEqual(proof["files"][0]["proof_ranges"], [[1, text.count("\n")]])

    def test_recover_after_damage_at_different_stages_of_typing(self):
        start = "def count := 3\ntheorem sample : True := by\n  let page := "
        after = "\n  trivial\n\n/-- Latest estimate. -/\ndef capacity : Nat := sorry\n#guard true"
        for name in ("verso", "#doc", "#docs"):
            for suffix in (
                "(",
                "(.none",
                '(.none "Transit"',
                '(.none "Transit"\n  ::',
                '(.none "Transit"\n  :::',
                "(.none\n  :::\n  Text.\n  :::",
            ):
                with self.subTest(name=name, suffix=suffix):
                    r = report(start + name + " " + suffix + after)
                    self.assertEqual(r["summary"]["checks"], 1)
                    self.assertEqual(r["summary"]["units"], 2)
                    self.assertEqual(
                        [i["declaration"] for i in r["findings"] if i["rule"] == "COR001"],
                        ["capacity"],
                    )
                    self.assertFalse(gate(r, fail_on="error")["passed"])

    def test_typing_the_header_one_character_at_a_time(self):
        after = "\n/-- Missing minutes. -/\ndef minutes : Nat := sorry\n#guard true"
        headers = [
            ("", '#doc (.none) "Guide" =>'),
            ("", '#docs (.none) page "Guide" :=\n:::::::'),
            ("def guide := ", 'verso (.none) "Guide"\n:::'),
            ("def guide : VersoDoc .none := ", 'verso "Guide"\n::::'),
            ("def guide := ", '#doc (.none) "Title" =>'),
            ("theorem ok : True := by\n  let page := ", 'verso (.none) "Title"\n  :::'),
        ]
        for prefix, header in headers:
            for end in range(1, len(header) + 1):
                fragment = header[:end]
                if fragment.endswith("=>"):
                    continue  # A complete terminal header consumes the entire file.
                with self.subTest(prefix=prefix, fragment=fragment):
                    text = (
                        prefix + fragment + ("\n  trivial" if prefix.startswith("theorem") else "")
                    )
                    r = report(text + after)
                    missing = [i for i in r["findings"] if i["rule"] == "COR001"]
                    self.assertEqual([i["declaration"] for i in missing], ["minutes"])
                    self.assertEqual(r["summary"]["checks"], 1)
                    self.assertFalse(gate(r, fail_on="error")["passed"])

    def test_unfinished_genre_and_raw_title_before_declarations(self):
        for header in (
            '#doc (if true then) "Title" =>',
            '#doc (let a :=) "Title" =>',
            '#doc (.none) r##"Title',
            '#docs (.none) page r#"Title',
            "#doc (.",
        ):
            with self.subTest(header=header):
                r = report(header + "\nprivate def remaining : Nat := sorry\n")
                self.assertEqual(
                    [i["declaration"] for i in r["findings"] if i["rule"] == "COR001"],
                    ["remaining"],
                )

    def test_complete_multiline_titles_and_non_document_strings_stay_opaque(self):
        for title in (
            '"Title\ndef printed := sorry\nEnd"',
            'r#"Title\ndef printed := sorry\nEnd"#',
        ):
            r = report("def page := verso (.none) " + title + "\n:::\nContents\n:::\n")
            self.assertEqual(r["summary"]["units"], 1)
            self.assertFalse(any(i["rule"] == "COR001" for i in r["findings"]))
        r = report('def pending : String := "An ordinary string\ndef printed := sorry')
        self.assertFalse(any(i["rule"] == "COR001" for i in r["findings"]))

    def test_complete_parenthesized_calls_remain_ordinary(self):
        defs = "def verso (x : Nat) := x\ndef constant : Nat := 7\n"
        for count in (1, 2, 7):
            expression = "verso (" * count + "\nconstant\n" + ")" * count
            for head in (
                "def page : Nat := ",
                "theorem ok : True := (fun (_ : Nat) => trivial) <| ",
            ):
                r = report(defs + head + expression)
                self.assertFalse(any(i["severity"] == "error" for i in r["findings"]))
                self.assertFalse(r["files"][0]["unknown_commands"])
                self.assertEqual(r["summary"]["units"], 2 + int(head.startswith("def")))

    def test_scoped_ordinary_names_are_values_and_proof_inputs(self):
        from tests.test_guard_operands import WORDS

        for name in WORDS:
            decl = f"def {name} (n : Nat) := n\n"
            for wrapper in WRAPS:
                for sep in (" ", "\n"):
                    with self.subTest(name=name, wrapper=wrapper, sep=sep):
                        body = wrapper + sep + name
                        r = report(decl + "def mark : Nat := " + body + " 7\n#guard mark == 7")
                        self.assertEqual(r["summary"]["units"], 2)
                        self.assertEqual(r["summary"]["checks"], 1)
                        self.assertFalse(r["files"][0]["unknown_commands"])
                        self.assertTrue(gate(r, fail_on="error")["passed"])
                        proof = "theorem ok : True := (fun (_ : Nat) => trivial) <| 1 +\n"
                        r = report(decl + proof + body + " sorry")
                        self.assertEqual(r["summary"]["units"], 1)
                        self.assertFalse(r["files"][0]["unknown_commands"])
                        self.assertEqual(r["score"], report(decl)["score"])

    def test_prefixed_and_anonymous_declarations_after_an_unfinished_title(self):
        for title in ('verso (.none) "Trip', 'verso r#"Trip', '#doc (.none) "Trip'):
            for declaration in (
                "@[inline] def late",
                "@[inline] private def late",
                "nonrec def late",
                "example",
                "def late",
                "/-- Time. -/ def late",
            ):
                with self.subTest(title=title, declaration=declaration):
                    self.assert_recovers(title, declaration + " : Nat := sorry")

    def test_outer_parenthesis_around_a_document_draft(self):
        for outer in ("some (", "some (id (", "[(", "((("):
            for start in ("verso (.", "verso (.none", 'verso (.none) "Trip', 'verso r##"Trip'):
                for after in (
                    "@[inline] def late : Nat := sorry",
                    "/-- Trips. -/ def late : Nat := sorry",
                    "example : Nat := sorry",
                    "#eval (sorry : Nat)",
                ):
                    with self.subTest(outer=outer, start=start, after=after):
                        self.assert_recovers(outer + start, after)

    def assert_recovers(self, start: str, after: str):
        code = "def trips := 3\n#guard true\ntheorem ok : True := by\n  let page := "
        r = report(code + start + "\n  trivial\n\n" + after)
        self.assertEqual([i["line"] for i in r["findings"] if i["rule"] == "COR001"], [7])
        self.assertEqual(r["summary"]["units"], 2)
        self.assertEqual(r["files"][0]["proof_ranges"], [[3, 5]])
        self.assertFalse(gate(r, fail_on="error")["passed"])

    def test_operand_aliases_anywhere_inside_a_value(self):
        cases = (
            ("Nat", "if {} then 3 else 0"),
            ("Nat", "if\n{} then 3 else 0"),
            ("Nat", "match {} with | true => 3 | _ => 0"),
            ("Nat", "match\n{} with | true => 3 | _ => 0"),
            ("Option Bool", "do\n  return {}"),
            ("Bool", "\n  have k := true\n  {} && k"),
            ("Bool", "\n  let k := true\n  {} && k"),
            ("Option Bool", "do\n  pure ()\n  return {}"),
            ("Bool", "!( !({}) )"),
        )
        for typ, body in cases:
            for scope in WRAPS:
                for name in ("constant", "prelude", "register_option"):
                    with self.subTest(body=body, scope=scope, name=name):
                        start = f"def {name} : Bool := true\ndef mark : {typ} := "
                        use = body.format(scope + " " + name)
                        r = report(start + use)
                        self.assertTrue(gate(r, fail_on="error")["passed"])
                        self.assertEqual(r["summary"]["units"], 2)
                        self.assertFalse(r["files"][0]["unknown_commands"])
                        self.assertEqual(
                            r["files"][0]["declarations"][-1]["end_line"], 2 + use.count("\n")
                        )

    def test_explicit_wrapped_commands_following_a_value(self):
        for indent in ("", "  "):
            for wrap in WRAPS:
                with self.subTest(indent=indent, wrap=wrap):
                    cmd = indent + wrap.replace("\n", "\n" + indent)
                    code = "namespace Main\ndef read : Nat := 1\n"
                    code += cmd + "\n" + indent + "lemma first : True := by sorry\n"
                    code += cmd + "\n" + indent + "def remain : Nat := sorry\nend Main"
                    r = report(code)
                    self.assertEqual(r["summary"]["proofs_excluded"], 1)
                    self.assertEqual(r["summary"]["units"], 2)
                    self.assertEqual(
                        [f["declaration"] for f in r["findings"] if f["rule"] == "COR001"],
                        ["Main.remain"],
                    )

    def test_command_wrappers_after_complete_functions(self):
        for value in ("pure", "fun n => some n"):
            for prefix in ("\n", "\n  ", " "):
                for wrap in WRAPS:
                    with self.subTest(value=value, prefix=prefix, wrap=wrap):
                        start = "def emit : Nat → Option Nat := " + value
                        pair = start + prefix + wrap + "\ndef takeTwo : Nat := 2"
                        r = report(pair + "\n#guard takeTwo == 2")
                        self.assertEqual(r["summary"]["units"], 2)
                        self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 1)
                        self.assertTrue(gate(r, fail_on="error")["passed"])

    def test_decl_name_macro_and_remainder_are_distinct(self):
        src = """def title : Lean.Name := decl_name%
open Nat in
def late : Nat := succ 1
def cutoff (decl_name : Nat) : Nat := decl_name %
open Nat in
succ 1
#guard cutoff 3 == 1
#guard title == `title
"""
        r = report(src)
        self.assertEqual([d["end_line"] for d in r["files"][0]["declarations"]], [1, 3, 6])
        self.assertEqual(r["summary"]["checks"], 2)
        self.assertTrue(gate(r, fail_on="error")["passed"])
        broken = report(src.replace("succ 1\n#guard cutoff", "sorry\n#guard cutoff"))
        self.assertEqual([f["line"] for f in broken["findings"] if f["rule"] == "COR001"], [6])

    def test_postfix_star_before_a_fresh_command(self):
        example = """import Lean.Elab.Tactic.SolveByElim
example (ticks : Nat) : Nat × Nat := by
  constructor
  solve_by_elim*
"""
        for after in (
            "open Nat in\ndef extra : Nat := succ 1\n#guard extra == 2",
            '#doc (.none) "Notes" =>\nAn example.\n',
        ):
            with self.subTest(next_command=after):
                r = report(example + after)
                self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 4)
                self.assertTrue(gate(r, fail_on="error")["passed"])

    def test_return_without_an_argument_before_command_scopes(self):
        before = "def done : Option Unit := do\n  return\n"
        for wrapper in WRAPS:
            for after in ("def later : Nat := succ 1\n#guard later == 2", "#guard done == some ()"):
                with self.subTest(wrapper=wrapper, after=after):
                    r = report(before + wrapper + "\n" + after)
                    self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 2)
                    self.assertEqual(r["summary"]["checks"], 1)
                    self.assertTrue(gate(r, fail_on="error")["passed"])

    def test_ordinary_multiplication_with_a_tactic_name(self):
        for wrap in WRAPS:
            for sep in ("", " ", "\n  "):
                with self.subTest(scope=wrap, sep=sep):
                    start = "def result (solve_by_elim : Nat) : Nat := solve_by_elim"
                    t = start + sep + "*\n" + wrap + "\nsorry"
                    r = report(t)
                    self.assertEqual(
                        [i["line"] for i in r["findings"] if i["rule"] == "COR001"],
                        [t.count("\n") + 1],
                    )
                    self.assertFalse(gate(r, fail_on="error")["passed"])

    def test_command_aliases_and_ordinary_alias_uses(self):
        for scope in WRAPS:
            for word in ("lemma", "fact", "corollary", "proposition"):
                with self.subTest(scope=scope, word=word):
                    start = f"def seats : Nat := 2 {scope}\n"
                    claim = f"{word} enough : True := "
                    after = "\n#guard seats == 2"
                    r = report(start + claim + "sorry" + after)
                    clean = report(start + claim + "trivial" + after)
                    self.assertEqual(r, clean)
                    self.assertEqual(r["summary"]["proofs_excluded"], 1)
                    self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 1)
                    self.assertNotIn("enough", str(r["findings"]))
                    call = f"def seats ({word} : Nat → Nat → Nat) (n : Nat) := {scope}\n"
                    program = report(call + word + " n (sorry : Nat)")
                    self.assertEqual(program["summary"]["proofs_excluded"], 0)
                    self.assertFalse(gate(program, fail_on="error")["passed"])

    def test_a_scope_in_an_operand_or_exact_tactic_stays_in_the_value(self):
        head = "def constant : Bool := false\n"
        for e in ("!\n", "by\n  exact\n    ", "by\n  exact !\n    "):
            for scope in WRAPS:
                with self.subTest(prefix=e, scope=scope):
                    code = head + "def answer : Bool := " + e + scope + " constant"
                    r = report(code)
                    self.assertEqual(r["summary"]["units"], 2)
                    self.assertEqual(
                        r["files"][0]["declarations"][-1]["end_line"], code.count("\n") + 1
                    )
                    self.assertTrue(gate(r, fail_on="error")["passed"])

    def test_scopes_before_extension_commands_are_separate(self):
        for wrapper in WRAPS:
            for payload in (
                "customMessage",
                "builtin_dsimproc [simp] read (Char.toUpper _) := known",
            ):
                with self.subTest(wrapper=wrapper, payload=payload):
                    entry = "def seen : Nat := 2\n"
                    r = report(entry + wrapper + "\n" + payload + "\ndef left := 3")
                    self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 1)
                    self.assertEqual(r["summary"]["units"], 2)

    def test_incomplete_operator_before_a_fresh_command(self):
        for prefix in ("1 +", "2 *", "id <|", "1 %", "by\n  exact"):
            for scope in WRAPS:
                for command in ("def right := 3", "#guard true", "lemma ok : True := sorry"):
                    with self.subTest(prefix=prefix, scope=scope, command=command):
                        text = "def left : Nat := " + prefix + "\n" + scope + "\n" + command
                        r = report(text)
                        errors = [f["rule"] for f in r["findings"] if f["severity"] == "error"]
                        self.assertEqual(errors, ["COR005"])
                        self.assertEqual(r["summary"]["units"], 1 + int(command.startswith("def")))
                        self.assertEqual(
                            r["summary"].get("checks", 0), int(command.startswith("#guard"))
                        )
                        self.assertEqual(
                            r["summary"]["proofs_excluded"], int(command.startswith("lemma"))
                        )

    def test_index_after_list_or_array_and_boolean_prefix(self):
        for wrap in WRAPS:
            for indexed in ("[9][0]!", "#[9][0]!"):
                for following in (
                    "#guard first == 9",
                    "def second : Nat := succ 1\n#guard first + second == 11",
                ):
                    with self.subTest(scope=wrap, index=indexed, later=following):
                        r = report(f"def first : Nat := {indexed}\n{wrap}\n{following}")
                        self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 1)
                        self.assertEqual(
                            [f["line"] for f in r["findings"] if f["rule"] == "COR003"], [1]
                        )
                        self.assertTrue(gate(r, fail_on="error")["passed"])
            prefix = report(f"def balance : Bool := !\n{wrap}\nsorry")
            self.assertEqual(
                [f["rule"] for f in prefix["findings"] if f["severity"] == "error"], ["COR001"]
            )

    def test_tactic_after_bindings_does_not_consume_a_command_scope(self):
        for binder in ("let", "have"):
            for scope in WRAPS:
                with self.subTest(binder=binder, scope=scope):
                    t = "import Lean.Elab.Tactic.SolveByElim\n"
                    t += "example (ticks : Nat) : Nat × Nat := by\n"
                    t += f"  {binder} counter : Nat := ticks\n  constructor\n  solve_by_elim*\n"
                    r = report(t + scope + "\ndef extra : Nat := succ 1\n#guard extra == 2")
                    self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 5)
                    self.assertTrue(gate(r, fail_on="error")["passed"])

    def test_alias_call_in_a_scoped_result_type(self):
        for word in ("lemma", "constant", "fact", "corollary"):
            for scope in WRAPS:
                with self.subTest(word=word, scope=scope):
                    defs = f"abbrev {word} (_ : Nat) := Nat\n"
                    start = f"def mark (n : Nat) : {scope} {word} n := "
                    r = report(defs + start + "sorry")
                    self.assertEqual(r["summary"]["proofs_excluded"], 0)
                    self.assertEqual(
                        [f["rule"] for f in r["findings"] if f["severity"] == "error"], ["COR001"]
                    )
                    fixed = report(defs + start + "3\n#guard mark 0 == 3")
                    self.assertEqual(fixed["summary"]["units"], 2)
                    self.assertTrue(gate(fixed, fail_on="error")["passed"])

    def test_scoped_proof_alias_after_a_check(self):
        entry = "def first : Nat := 2\n#guard first == 2\n"
        for scope in WRAPS:
            for space in (" ", "\n  "):
                with self.subTest(scope=scope, space=space):
                    use = entry + "  " + scope + space + "lemma hidden : True := "
                    r = report(use + "sorry")
                    self.assertEqual(r["summary"]["proofs_excluded"], 1)
                    self.assertEqual(r, report(use + "trivial"))
                    self.assertEqual(r["summary"]["checks"], 1)

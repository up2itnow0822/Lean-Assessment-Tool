"""Document text is outside the Lean program. Keep the surrounding expressions."""

import json
import unittest

from lean_assess.engine import assess, assess_programs
from lean_assess.model import Semantic, Source
from lean_assess.policy import Policy
from lean_assess.proofs import project

TEXT = """This is an example document.
```lean
def phantom : Nat := sorry
theorem phantomFact : True := sorry
#guard false
run_cmd IO.println "INSIDE_DOCUMENT"
```
Here are /- and a " in prose."""
BEFORE = "def insideProgram : Nat := sorry\ntheorem factHere : True := sorry\n"
AFTER = "\ndef later : Nat := sorry\n#guard 2 == 2\n"


def review(text: str) -> dict:
    return assess({"Review.lean": text})


def holes(r: dict) -> list[str]:
    return [x["declaration"] for x in r["findings"] if x["rule"] == "COR001"]


class DocumentTests(unittest.TestCase):
    def test_terminal_headers(self):
        for head in (
            '#doc (.none) "Field" =>',
            '  #doc (Guide) r#"Field"# =>',
            '#doc (Manual) "Title with \\" in it" =>',
        ):
            with self.subTest(head=head):
                r = review(BEFORE + head + "\n" + TEXT)
                self.assertEqual(holes(r), ["insideProgram"])
                self.assertEqual(r["files"][0]["unknown_commands"], [3])
                self.assertEqual(r["summary"]["units"], 1)

    def test_document_value_preserves_enclosing_definition(self):
        for intro in ("", "\n", "\n  ", "render <| ", "\n  render <| "):
            with self.subTest(intro=intro):
                header = "def guide : VersoDoc .none := " + intro + '#doc ((.none)) "Field" =>'
                r = review(BEFORE + header + "\n" + TEXT)
                self.assertEqual(holes(r), ["insideProgram"])
                self.assertEqual(
                    [x["name"] for x in r["files"][0]["declarations"]], ["insideProgram", "guide"]
                )
                self.assertEqual(r["files"][0]["unknown_commands"], [3 + intro.count("\n")])
                self.assertEqual(r["summary"]["proofs_excluded"], 1)
                self.assertEqual(
                    [i["rule"] for i in r["findings"] if i["severity"] == "error"], ["COR001"]
                )

    def test_body_content_never_changes_the_report(self):
        for head, stop in (
            ('def guide := #doc (.none) "Guide" =>', ""),
            ('#doc (.none) "Guide" =>', ""),
            ('#docs (.none) label "Guide" :=\n:::::::', "\n:::::::" + AFTER),
            ('def g := verso (.none) "Guide"\n::::', "\n::::" + AFTER),
            ('def g : VersoDoc .none := verso "Guide"\n:::', "\n:::" + AFTER),
        ):
            with self.subTest(head=head):
                raw = BEFORE + head + "\n" + TEXT + stop
                plain = raw.replace(TEXT, "\n" * TEXT.count("\n"))
                a = review(raw)
                self.assertEqual(a, review(plain))
                self.assertNotIn("phantom", json.dumps(a))
                self.assertEqual(
                    holes(a), ["insideProgram", "later"] if stop else ["insideProgram"]
                )
                self.assertEqual(a["files"][0]["unknown_commands"], [3])

    def test_each_term_delimiter_and_program_suffix(self):
        for n in range(3, 12):
            fence = ":" * n
            with self.subTest(width=n):
                r = review(
                    'def pair := (verso (.none) "Title"\n'
                    + fence
                    + "\n"
                    + TEXT
                    + "\n"
                    + fence
                    + ", (sorry : Nat))"
                    + AFTER
                )
                self.assertEqual(holes(r), ["pair", "later"])
                self.assertEqual(r["summary"]["checks"], 1)
                self.assertEqual(r["files"][0]["unknown_commands"], [1])

    def test_named_document_does_not_end_at_a_shorter_directive(self):
        code = '  #docs (.none) «page 1» "Field" := :::::::\n::::card\n' + TEXT
        r = review(BEFORE + code + "\n::::\n   :::::::" + AFTER)
        self.assertEqual(holes(r), ["insideProgram", "later"])
        self.assertEqual(r["files"][0]["unknown_commands"], [3])
        self.assertEqual(r["summary"]["proofs_excluded"], 1)

    def test_inert_and_malformed_spelling(self):
        for context in (
            'def story := r#"text\n#doc (.none) "Field" =>\n"#',
            "def «#doc» : Nat := 1",
            '/- #doc (Manual) "Field" => -/',
            'macro "foo" : term => `(term| #doc (.none) "T" =>)',
            '#doc (.none "Title" =>',
            '#doc (.none) "No arrow"',
            '#doc "No genre" =>',
            "#doc (.none) =>",
            '#docs (.none) a "Field" :=\n:::::::\n::::::::',
            'def story := verso "Field"\n::::\n:::',
        ):
            with self.subTest(context=context):
                self.assertEqual(holes(review(context + AFTER)), ["later"])

    def test_same_line_controls_and_diagnostics_are_scoped(self):
        r = review('def guide := #doc (.none) "Field" => An example \u202e def bogus := sorry')
        self.assertFalse(any(i["rule"] in {"COR001", "COR005", "SEC006"} for i in r["findings"]))
        self.assertNotIn("bogus", json.dumps(r))

    def test_document_in_a_guard_does_not_hide_the_assertion(self):
        check = (
            '#guard (verso (.none) "Field"\n'
            ':::\nThis is an example document.\n:::).toPart.titleString == "Other"'
        )
        msg = {"severity": "error", "kind": "", "data": "PRIVATE_CHECK_MESSAGE"}
        sem = Semantic(
            guards={0: len(check)},
            messages=[
                dict(msg, pos={"line": 3, "column": 0}),
                dict(msg, pos={"line": 4, "column": 4}),
            ],
        )
        p = project(Source("F.lean", check + AFTER), sem)
        r = assess_programs([p], Policy())
        self.assertEqual([i["line"] for i in r["findings"] if i["rule"] == "COR011"], [1])
        self.assertNotIn("PRIVATE_CHECK_MESSAGE", json.dumps(r))
        self.assertEqual(holes(r), ["later"])

    def test_genre_and_closing_line_are_program_code(self):
        text = (
            'def page := (verso (show Genre from sorry) "Port"\n'
            ":::\nexample with sorry\n:::, (sorry : Nat))"
        )
        msg = {"severity": "error", "kind": "", "data": "PRIVATE_BODY_MESSAGE"}
        sem = Semantic(messages=[dict(msg, pos={"line": 3, "column": 0})])
        p = project(Source("F.lean", text), sem)
        r = assess_programs([p], Policy())
        self.assertEqual([i["line"] for i in r["findings"] if i["rule"] == "COR001"], [1, 4])
        self.assertNotIn("PRIVATE_BODY_MESSAGE", json.dumps(r))

    def test_scoped_terms_inside_values_and_proofs(self):
        term = '#doc (.none) "Guide" =>\nA note.\n'
        for context in ("open Nat in", "set_option pp.all true in", "open Nat in open Int in"):
            for ws in (" ", "\n", "\n  "):
                with self.subTest(prefix=context, whitespace=ws):
                    wrap = context + ws
                    code = "def page : VersoDoc .none :=" + ws + wrap
                    r = review(code + term)
                    self.assertEqual(r["summary"]["units"], 1)
                    self.assertEqual(r["files"][0]["unknown_commands"], [1 + code.count("\n")])
                    self.assertFalse(any("move_key" in i for i in r["findings"]))
                    self.assertEqual(
                        holes(review(code + term.replace(".none", "show Genre from sorry"))),
                        ["page"],
                    )
                    proof = "theorem test : True := (fun (_ : VersoDoc .none) => trivial) <| "
                    self.assertFalse(review(proof + wrap + term)["files"][0]["unknown_commands"])
            # A wrapper around a top-level command must not attach it to the previous value.
            r = review("def keep := 1\n  " + context + "\n  " + term)
            self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 1)
            self.assertEqual(r["files"][0]["unknown_commands"], [3])

    def test_incomplete_header_never_extends_the_previous_proof(self):
        for genre in ("([.none)", "({.none)", "(.none])", "(⟨.none)", "(show Genre from)"):
            with self.subTest(genre=genre):
                code = f'#doc {genre} "Title" =>\n'
                self.assertEqual(holes(review(code + AFTER)), ["later"])
        proof = 'theorem ok : True := by\n  let page := verso (.none "T"\n  :::\n  Text.\n  :::\n  trivial'
        r = review(proof + AFTER)
        self.assertEqual(holes(r), ["later"])
        self.assertEqual(r["summary"]["checks"], 1)

    def test_two_bounded_terms_in_one_definition(self):
        src = 'def guides := (\n  verso (.none) "Red"\n  :::\n  A paragraph.\n  :::,\n'
        src += '  verso (.none) "Blue"\n  ::::\n  This is an example.\n  ::::)' + AFTER
        r = review(src)
        self.assertEqual(r["files"][0]["unknown_commands"], [2, 6])
        self.assertEqual(r["summary"]["units"], 2)
        self.assertEqual(holes(r), ["later"])

    def test_doc_inside_proof_does_not_change_scope(self):
        proof = 'theorem record : True := by\n  let d := verso (.none) "Field"\n    :::\n    This is an example.\n    :::\n  trivial'
        p = project(Source("F.lean", proof + AFTER))
        self.assertEqual(len(p.proofs), 1)
        self.assertFalse(p.unknown)
        self.assertEqual([u.name for u in p.units], ["later"])

    def test_no_body_equality_claim_for_different_documents(self):
        a = 'def first := verso (.none) "Same"\n:::\nRed\n:::\n'
        b = a.replace("Red", "Blue").replace("first", "second")
        p = Policy(duplicate_tokens=5)
        report = assess({"F.lean": a + b}, p)
        self.assertNotIn("CON003", [i["rule"] for i in report["findings"]])
        self.assertTrue(report["findings"])
        self.assertFalse(any("move_key" in i for i in report["findings"]))

    def test_fence_text_is_an_example_in_a_term(self):
        for ticks in ("```", "````"):
            for inside in (":::", ":::::", "    :::"):
                with self.subTest(ticks=ticks, inside=inside):
                    code = 'def guide := verso (.none) "Guide"\n:::\n'
                    code += (
                        ticks + "\n" + inside + "\nThis is an example.\n" + ticks + "\n:::" + AFTER
                    )
                    r = review(code)
                    self.assertEqual(r["summary"]["units"], 2)
                    self.assertEqual(holes(r), ["later"])
                    self.assertTrue(all(x["rule"] != "COR005" for x in r["findings"]))

    def test_ordinary_function_named_verso_does_not_end_a_group(self):
        defs = "def verso (x : Nat) : Nat := x\ndef constant : Nat := 7\n"
        call = "verso (\nconstant\n)\n"
        program = review(defs + "def title : Nat := " + call + "#guard title == 7\n")
        self.assertEqual(program["summary"]["units"], 3)
        self.assertEqual(program["summary"]["checks"], 1)
        self.assertFalse(any(i["severity"] == "error" for i in program["findings"]))
        proof = "theorem ok : True := (fun (_ : Nat) => trivial) <| "
        r = review(defs + proof + call)
        self.assertEqual(r["summary"]["units"], 2)
        self.assertEqual(r["files"][0]["proof_ranges"], [[3, 5]])
        self.assertEqual(r["score"], review(defs)["score"])

    def test_indented_wrappers_on_named_document_commands(self):
        command = '#docs (.none) page "Title" :=\n:::::::\nA paragraph.\n:::::::'
        for wrapper in ("open Nat in", "set_option pp.all true in"):
            with self.subTest(wrapper=wrapper):
                r = review("def keep : Nat := 2\n  " + wrapper + "\n  " + command + AFTER)
                self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 1)
                self.assertEqual(holes(r), ["later"])

    def test_wrapped_bounded_values_and_proofs(self):
        term = 'verso (.none) "Title"\n:::\nA paragraph.\n:::'
        for wrapper in ("open Nat in", "set_option pp.all true in", "open Nat in\nopen Int in"):
            for extra in ("", "show VersoDoc .none from\n", "id <|\n"):
                with self.subTest(wrapper=wrapper, extra=extra):
                    prefix = wrapper + "\n" + extra
                    code = "def page : VersoDoc .none :=\n" + prefix
                    r = review(code + term + AFTER)
                    self.assertEqual(holes(r), ["later"])
                    self.assertFalse(any(i["rule"] == "COR005" for i in r["findings"]))
                    self.assertEqual(
                        r["files"][0]["declarations"][0]["end_line"], code.count("\n") + 2
                    )
                    proof = "theorem ok : True := (fun (_ : VersoDoc .none) => trivial) <|\n"
                    self.assertFalse(
                        review(proof + prefix + term + AFTER)["files"][0]["unknown_commands"]
                    )
                    genre = term.replace(".none", "show Genre from sorry")
                    self.assertEqual(holes(review(code + genre)), ["page"])

    def test_terminal_body_after_a_local_binding(self):
        for binding in ("let f := 3", "have _ : True := trivial"):
            with self.subTest(binding=binding):
                header = "def page : VersoDoc .none :=\nopen Nat in\n  " + binding
                r = review(header + '\n  #doc (.none) "Title" =>\nNote.\n')
                self.assertEqual(r["files"][0]["declarations"][0]["end_line"], 4)
                self.assertFalse(any("move_key" in i for i in r["findings"]))

    def test_open_in_preserves_existing_move_identity(self):
        # Record the v1.19 installed command's key for the indented program.
        for indent in ("  ", ""):
            code = f"def advance (start : Nat) : Nat :=\n{indent}open Nat in\n{indent}start + 1\n"
            findings = review(code)["findings"]
            self.assertEqual([i["rule"] for i in findings], ["CLR001"])
            self.assertEqual(findings[0]["move_key"], "aee713f826f95455652d7ec672644987")

    def test_column_one_scopes_in_ordinary_lean_terms(self):
        code = """def duration (start : Nat) : Nat :=
open Nat in
start + 1
#guard duration 4 == 5

def tomorrow : Nat :=
set_option pp.all true in
show Nat from 5
#guard tomorrow == 5

theorem good : True := (fun (_ : Nat) => trivial) <|
open Nat in
42
"""
        r = review(code)
        self.assertEqual(r["summary"]["checks"], 2)
        self.assertFalse(any(i["severity"] == "error" for i in r["findings"]))
        self.assertEqual([u["end_line"] for u in r["files"][0]["declarations"]], [3, 8])
        self.assertEqual(r["files"][0]["proof_ranges"], [[11, 13]])

    def test_list_and_quote_prefixes_can_open_a_code_block(self):
        # A closing backtick fence aligns with the opener, past the list marker.
        for prefix in ("- ", "*  ", "+ ", "1. ", "10) ", "> ", ">", "> - ", "  4. > "):
            with self.subTest(prefix=prefix):
                pad = " " * len(prefix)
                code = 'def guide := verso (.none) "Guide"\n:::\n'
                block = [prefix + "```", pad + ":::", pad + "def printed := sorry", pad + "```"]
                r = review(code + "\n".join(block) + "\n:::" + AFTER)
                self.assertEqual(r["summary"]["units"], 2)
                self.assertEqual(holes(r), ["later"])
                self.assertEqual(r["summary"]["checks"], 1)

    def test_block_can_start_on_the_opening_line(self):
        for prefix in ("::: ", "::: > ", "::: - ", ":::", "::::: ", ":::>>> ", "  ::: > "):
            with self.subTest(prefix=prefix):
                pad = " " * len(prefix)
                fence = ":" * prefix.count(":")
                text = 'def guide := verso (.none) "Guide"\n'
                block = [prefix + "```", pad + fence, pad + "def printed := sorry", pad + "```"]
                r = review(text + "\n".join(block) + "\n" + fence + AFTER)
                self.assertEqual(holes(r), ["later"])
                self.assertEqual(r["summary"]["units"], 2)

    def test_document_opener_whitespace_is_part_of_the_body(self):
        for intro, close in (
            ('#doc (.none) "Title" =>', ""),
            ('verso (.none) "Title"\n:::', "\n:::"),
        ):
            with self.subTest(intro=intro):

                def page(padding, intro=intro, close=close):
                    header = "/-- Note. -/\ndef note : VersoDoc .none := " + intro
                    text = header + padding + "\nA message." + close
                    return assess({"Page.lean": text}, Policy(line_length=28))

                base = page("")
                self.assertIn("FMT003", [i["rule"] for i in base["findings"]])
                for padding in ("   ", "\t ", "  \u202e"):
                    self.assertEqual(base, page(padding))
        src = 'def pair := (verso (.none) "Title"\n:::\nNote\n:::, 5)   '
        self.assertIn("FMT001", [i["rule"] for i in review(src)["findings"]])

    def test_quotation_keeps_the_document_omission(self):
        card = (
            "def stationCard : Lean.MacroM Lean.Syntax := do\n"
            '  let page ← `(term| verso (.none) "Service"\n'
            ":::\nSouthbound.\n:::)\n"
            "  let data := page.raw\n  let result := data\n  pure result\n"
        )
        other = card.replace("South", "North")
        pair = review(card + other.replace("stationCard", "routeCard"))
        self.assertNotIn("CON003", [i["rule"] for i in pair["findings"]])
        self.assertFalse(pair["files"][0]["unknown_commands"])
        before = assess({"South.lean": card})
        after = assess({"North.lean": other}, baseline=before)
        self.assertTrue(after["findings"])
        self.assertFalse(any("move_key" in i for i in after["findings"]))
        self.assertFalse(after["comparison"].get("possible_moves"))
        ordinary = card.replace(
            'verso (.none) "Service"\n:::\nSouthbound.\n:::', '"verso:document"'
        )
        self.assertTrue(any("move_key" in i for i in review(ordinary)["findings"]))

    def test_named_document_closes_before_parsing_blocks(self):
        # A #docs command searches the raw delimiter, even inside an
        # unterminated example. Keep following code available for review.
        code = '#docs (.none) label "Text" :=\n:::::::\n```\n:::::::' + AFTER
        self.assertEqual(holes(review(code)), ["later"])

    def test_marker_limit_does_not_drop_later_values(self):
        source = 'def sample := verso "Heading"\n::::::::::::\nText\n::::::::::::' + AFTER
        self.assertEqual(holes(review(source)), ["later"])
        # Repeated damaged openers, none with a matching close.
        source = ('#docs (.none) text "T" :=\n:::::::\n::::::::\n' * 2000) + AFTER
        self.assertEqual(holes(review(source)), ["later"])

    def test_a_broken_code_fence_does_not_consume_the_next_term(self):
        for indent in ("", "  "):
            with self.subTest(indent=indent):
                first = (
                    'def one := verso (.none) "Left"\n' + indent + ":::\n```\n" + indent + ":::\n"
                )
                second = 'def two := #doc (.none) "Right" =>\n```\nA different example.\n```'
                r = review(first + AFTER + second)
                self.assertEqual(holes(r), ["later"])
                self.assertEqual(r["summary"]["checks"], 1)
                self.assertEqual(r["summary"]["units"], 3)
                self.assertEqual(r["summary"]["unknown_commands"], 2)


# Deliberately incomplete program used by the installed CLI and browser.
PAGE = """/-- A travel note. -/
def itinerary : VersoDoc .none := verso (.none) "Arrival"
::::
This is an example document.
```
def printed : Nat := sorry
#guard false
PRIVATE_DOCUMENT_BODY
```
::::
theorem note : True := by sorry
/-- Minutes until arrival. -/
def minutes : Nat := sorry
"""

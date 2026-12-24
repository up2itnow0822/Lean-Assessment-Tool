"""Document text is outside the Lean program. Keep the surrounding expressions."""

import json
import unittest

from lean_assess.engine import assess
from lean_assess.model import Source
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

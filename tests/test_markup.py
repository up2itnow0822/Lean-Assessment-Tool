"""Built-in HTML text, interpolation boundaries and syntax extensions."""

import shutil
import unittest

from lean_assess.lexer import lex
from lean_assess.model import Source
from lean_assess.render import render

from .test_projection import report, rules
from .test_semantics import trusted

CARD = r"""import Lean.Data.Html

open Lean

/-- The text includes code examples. -/
def card : Html := html%{<p>Do not type sorry or unsafeCast. (</p>}

/-- The closing parenthesis belongs to a computed caption. -/
def stamp (year : Nat) : Html := html%{({s!"{year})"}}

/-- Comments and prose are part of a document. -/
def about : Html := html%{<strong>-- no secrets</strong><!-- {sorry} -->}

/-- This expression still contains an unfinished program value. -/
def missing : Html := html%{<p>{(sorry : String)}</p>}

theorem ignored : True := by sorry

/-- Retained value. -/
def retained : Nat := 2
"""

MARKUP = r"""import Lean.Data.Html
open Lean

/-- A card with a literal title and a real unfinished label. -/
def text : Html := html%{<p title="PRIVATE_MARKER {sorry} >">sorry /- unsafeCast -- " ( { (sorry : String) }</p>}

/-- A computed title and an interpolated value. -/
def label : Html := html%{<a title={ (sorry : String) }>{s!"({(sorry : String)})"}</a>}

/-- Nested elements with a spread. -/
def children : Html := html%{<ul>{... [html%{<li>{(sorry : String)}</li>}]}</ul>}

/-- Markup comments and tag whitespace. -/
def caption : Html := html% /- comment -/ {<p -- {sorry}
  id=/- } -/"id0"><!-- } {sorry} -->def SECRET_MARKER : Nat := sorry</p>}

/-- Two splices, one unfinished datum. -/
def index : Html := html%{{toString (Fin.mk 0 (n := 2) (by sorry)).val}{(sorry : String)}}

/-- More attributes. -/
def attrs : Html := html%{<p {... [( "title", (sorry : String))]}>hello</p>}

/-- A tactic used to produce a data value. -/
def dataTactic : Html := html%{<p>{ (by exact sorry : String) }</p>}

theorem proof : True := sorry

/-- Data after the literal. -/
def remaining : Nat := sorry
"""

CUSTOM = r"""syntax "fragment%" "{" "(" num "}" : term

macro_rules
  | `(fragment%{($n:num}) => `($n)

/-- The number represented by a partial fragment. -/
def number : Nat := fragment%{(4}

theorem represented : number = 4 := by rfl
"""


TAG_NAMES = r"""import Lean.Data.Html
open Lean

/-- Even a brace can belong to the name of a tag or an attribute. -/
def weird : Html :=
  html%{<li{sorry} id{sorry}="ok">🚚 {(sorry : String)}</li{sorry}>}

/-- Do not confuse the next attribute name with a closing delimiter. -/
def odd : Html := html%{<p attr}="hi">PRIVATE_MARKER</p>}

/-- Only interpolated code in this card counts. -/
def attr : Html := html%{<my-tag} id{sorry}="hi">Hi {(sorry : String)}</my-tag}>}
"""


MODULO = """structure Count where
  value : Nat
instance : Mod Count where
  mod x y := ⟨x.value % y.value⟩
def remainder (html : Count) : Count := html%{ value := sorry }
def following : Nat := sorry
"""

EDGE = r"""import Lean.Data.Html
open Lean

def leading : Html := html%{<div }hint="a">sorry PRIVATE_MARKER unsafeCast</div>}
def rawExample : Html := html%{<p data-key=r#"X " {sorry} " "#>Hi {(sorry : String)}</p>}
def annotation (html : Nat) : Html := html%{ value := sorry }
def delayed : Html := html%{<strong>{by sorry}</strong>}
def badge : Html := html%{<a title={by exact sorry}>Go</a>}
def attrs : Html := html%{<div {by sorry}>Hello</div>}
def view : Html := html%{<div>{(by exact sorry : Html)}</div>}
def nested : Html := html%{<div>{(by exact sorry : Lean.Html)}</div>}
def spread : Html := html%{<p>{... (by sorry : List Html)}</p>}
def item : Html := html%{{toString (Fin.mk 0 (n := 1) (by sorry)).val}}
def localProof : Html := html%{{by
    have h : True := by sorry
    exact (sorry : Html)}}
"""


def punctuation(mark):
    return (
        CUSTOM.replace('"(" num', f'"{mark}" num').replace("fragment%{(", "fragment%{" + mark)
        + "def following : Nat := sorry\n"
    )


def grammar_batch():
    atoms = (
        ("num", "Nat", "4"),
        ("ident", "Nat", "demoValue"),
        ("str", "String", '"hello"'),
        ("char", "Char", "'a'"),
    )
    rows = ["/-- A public sample value. -/", "def demoValue : Nat := 5", ""]
    count = 0
    for mark in ("(", ")", "[", "⟨", "{", "⦃", "⟪"):
        for atom, typ, value in atoms:
            name, datum = f"read{count}", f"atom{count}"
            count += 1
            rows.extend(
                [
                    f'syntax "{name}%" "{{" "{mark}" {atom} "}}" : term',
                    "macro_rules",
                    f"  | `({name}%{{{mark}$n:{atom}}}) => `($n)",
                    "/-- Single datum from its notation. -/",
                    f"def {datum} : {typ} := {name}%{{{mark}{value}}}",
                    f"theorem reflected{count} : {datum} = {value} := by rfl",
                    "",
                ]
            )
    return "\n".join(rows)


def locations(r: dict):
    return [(a["rule"], a["line"], a["column"]) for a in r["findings"]]


class MarkupTests(unittest.TestCase):
    def check_card(self, r):
        self.assertEqual(r["summary"]["units"], 5)
        self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertEqual(locations(r), [("COR001", 15, CARD.splitlines()[14].index("sorry") + 1)])

    def check_markup(self, r):
        lines = MARKUP.splitlines()
        expected = [
            (line, lines[line - 1].rindex("sorry") + 1) for line in (5, 8, 11, 18, 21, 24, 29)
        ]
        expected.insert(1, (8, lines[7].index("sorry") + 1))
        self.assertEqual(r["summary"]["units"], 8)
        self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertEqual([(a, b) for code, a, b in locations(r) if code == "COR001"], expected)
        # The long literal ends at column 113 and the eight independent
        # examples form eight disconnected groups. Both are genuine notes.
        notes = [(f["rule"], f["line"]) for f in r["findings"] if f["rule"] != "COR001"]
        self.assertEqual(notes, [("COH002", 5), ("FMT003", 5)])
        self.assertTrue(all("sorry" in d["excerpt"] for d in r["findings"]))
        for kind in ("json", "html", "text", "markdown", "sarif"):
            text = render(r, kind)
            self.assertNotIn("PRIVATE_MARKER", text)
            self.assertNotIn("SECRET_MARKER", text)

    def test_text_and_attributes_are_not_programs(self):
        self.check_card(report(CARD))
        self.check_markup(report(MARKUP))

    def test_splices_preserve_postfix_operations_and_unicode_locations(self):
        text = "def title (xs : List String) : Html := html%{<p>🚚 Δ {xs.head!} unsafeCast</p>}"
        r = report(text)
        warnings = [(d["rule"], d["column"]) for d in r["findings"] if d["severity"] == "warning"]
        self.assertEqual(warnings, [("COR003", text.index("xs.head!") + 1)])
        self.assertTrue(all("unsafeCast" not in d["excerpt"] for d in r["findings"]))

    def test_balanced_comments_and_real_code_after_markup(self):
        text = """def box := html%{
<my-card data-item="}">do not enter "sorry" or /- here</my-card>
<!-- } def foo := by sorry -->
}
theorem hidden : True := sorry
def keep := sorry
"""
        result = report(text)
        self.assertEqual([t["name"] for t in result["files"][0]["declarations"]], ["box", "keep"])
        self.assertEqual([d["line"] for d in result["findings"] if d["rule"] == "COR001"], [6])
        self.assertNotIn("COR005", rules(text))
        self.assertEqual(result["files"][0]["declarations"][0]["end_line"], 4)

    def check_names(self, r):
        lines = TAG_NAMES.splitlines()
        self.assertEqual(
            locations(r),
            [("COR001", line, lines[line - 1].index("(sorry") + 2) for line in (6, 12)],
        )
        self.assertNotIn("PRIVATE_MARKER", render(r, "json"))

    def test_braces_inside_tag_and_attribute_names_are_text(self):
        self.check_names(report(TAG_NAMES))

    def check_edge(self, r):
        expected = [
            (i, EDGE.splitlines()[i - 1].rindex("sorry") + 1) for i in (5, 7, 8, 9, 10, 11, 12, 16)
        ]
        self.assertEqual([(b, c) for code, b, c in locations(r) if code == "COR001"], expected)
        self.assertEqual(r["summary"]["uncertain_regions"], 0)
        self.assertNotIn("PRIVATE_MARKER", render(r, "json"))
        self.assertFalse(any(f["rule"] in {"COR005", "COR006", "SEC002"} for f in r["findings"]))

    def test_direct_data_splices_raw_attributes_and_modulo(self):
        self.check_edge(report(EDGE))
        self.assertEqual(
            [line for code, line, _ in locations(report(MODULO)) if code == "COR001"], [5, 6]
        )

    def test_custom_quote_recovers_after_unpaired_symbols(self):
        for mark in ("[", "⟨", "{", "(", ")", "⦃", "⟪"):
            with self.subTest(mark=mark):
                original = punctuation(mark)
                for text in (original, original.replace("by rfl", "sorry")):
                    r = report(text)
                    self.assertFalse(any(f["rule"] == "COR005" for f in r["findings"]))
                    self.assertEqual(r["summary"]["proofs_excluded"], 1)
                    self.assertEqual(
                        [d["kind"] for d in r["files"][0]["declarations"]],
                        ["syntax", "macro_rules", "def", "def"],
                    )
                    self.assertEqual(
                        [line for code, line, _ in locations(r) if code == "COR001"], [10]
                    )
        open_piece = """syntax "openPiece%" "[" num : term
macro_rules
  | `(openPiece%[ $n:num) => `($n)
def usePiece : Nat := openPiece%[ 4
theorem handled : usePiece = 4 := by rfl
def checkPiece : Nat := sorry
"""
        r = report(open_piece)
        self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertEqual(r["summary"]["units"], 4)

    def test_only_complete_declared_syntax_controls_delimiters(self):
        self.assertNotIn("COR005", rules(CUSTOM))
        for replacement in (
            "fragment%{(4",
            "fragment%{(4}]",
            "fragment%{(x}",
            "other%{(4}",
            "fragment % {(4}",
            "(fragment%{(4}",
            "fragment%{(4.2}",
        ):
            with self.subTest(replacement=replacement):
                self.assertIn("COR005", rules(CUSTOM.replace("fragment%{(4}", replacement)))
        self.assertIn("COR005", rules("def unrelated : Nat := fragment%{(4}"))
        earlier = "def unrelated : Nat := fragment%{(4}\n"
        self.assertIn("COR005", rules(earlier + CUSTOM))
        twice = 'syntax "fragment%" "{" ident "}" : term\n' + CUSTOM
        self.assertIn("COR005", rules(twice))
        literals = """syntax "key%" "[" ident : term
syntax "label%" "{" ")" str "}" : term
def key : Nat := key%[ hello
def label : String := label%{)"PRIVATE_MARKER"}
def pending : Nat := sorry
"""
        r = report(literals)
        self.assertEqual([d["rule"] for d in r["findings"] if d["severity"] == "error"], ["COR001"])
        self.assertNotIn("PRIVATE_MARKER", render(r, "json"))

    def test_twenty_eight_complete_grammars(self):
        batch = grammar_batch()
        for engine in [report, trusted] if shutil.which("lean") else [report]:
            original = engine(batch)
            revised = engine(batch.replace("by rfl", "by sorry"))
            self.assertEqual(original["summary"]["units"], 85)
            self.assertEqual(original["summary"]["proofs_excluded"], 28)
            self.assertEqual(original["summary"], revised["summary"])
            self.assertEqual(original["score"], revised["score"])
            self.assertEqual(original["findings"], revised["findings"])
            self.assertEqual([d["rule"] for d in original["findings"]], ["COH002"])

    def test_distinct_quotations_with_unpaired_delimiters(self):
        for left, right in (("{{", "}}"), ("[", "]")):
            forms = f"""  | `(openPiece%{left} $n:num) => `($n)
  | `(closedPiece%{right} $n:num) => `($n)"""
            tokens = lex(Source("Example.lean", forms)).tokens
            self.assertEqual(sum(t.value.startswith("template:") for t in tokens), 4)
        # Lean's formatter accepts both spellings of a strict implicit binder.
        forms = """| `(binder| { { $ids* ⦄)
| `(binder| ⦃ $ids* } }) => true"""
        tokens = lex(Source("Example.lean", forms)).tokens
        self.assertEqual([t.line for t in tokens if t.value.startswith("template:")], [1, 2])

    def test_proofwidgets_uses_the_lean_html_parser(self):
        text = """import ProofWidgets
#html jsx%{<b>What, HTML in Lean?! PRIVATE_MARKER sorry</b>}
def badge := jsx%{<Widget count={xs.head!} valid={by sorry}>sorry</Widget>}
def title := jsx%{<div title={by sorry}>PRIVATE_MARKER {by sorry}</div>}
def item := jsx%{{toString (Fin.mk 0 (n := 1) (by sorry)).val}}
"""
        r = report(text)
        self.assertEqual([line for code, line, _ in locations(r) if code == "COR001"], [4, 4])
        self.assertEqual([line for code, line, _ in locations(r) if code == "COR003"], [3])
        self.assertEqual(r["summary"]["uncertain_regions"], 1)
        self.assertIn(("SEC005", 2, 1), locations(r))
        for kind in ("text", "json", "html", "sarif", "markdown"):
            self.assertNotIn("PRIVATE_MARKER", render(r, kind))

    def test_html_evaluation_is_code(self):
        text = """import Lean.Data.Html
open Lean
#html html%{<p>{(["a"].head!)}</p>}
#html html%{<p>{(sorry : String)}</p>}
#html "other"
def next : Nat := sorry
"""
        r = report(text)
        self.assertEqual([line for code, line, _ in locations(r) if code == "SEC005"], [3, 4, 5])
        self.assertEqual([line for code, line, _ in locations(r) if code == "COR001"], [4, 6])
        self.assertIn(("COR003", 3, 24), locations(r))
        if shutil.which("lean"):
            typed = trusted(text)
            self.assertEqual(
                [line for code, line, _ in locations(typed) if code == "COR006"], [4, 5]
            )
            self.assertIn(("COR003", 3, 24), locations(typed))

    def test_unclosed_and_too_deep_are_visible(self):
        for ending in ("<p>text", "<!-- }", '<span title="unterminated }', "{a}"):
            self.assertIn("COR005", rules("def card := html%{" + ending))
        with self.assertRaisesRegex(ValueError, "nesting"):
            report("def card := " + "html%{{" * 66 + "0" + "}}" * 66)
        self.assertIn("COR005", rules("def item := (1"))
        self.assertIn("COR001", rules("def x (myhtml : Nat) := myhtml%{value := sorry}"))
        self.assertIn("COR001", rules("def x (html : Nat) := html % {value := sorry}"))

    def test_custom_quotation_recovers_next_definition(self):
        r = report(CUSTOM)
        self.assertEqual(
            [d["kind"] for d in r["files"][0]["declarations"]], ["syntax", "macro_rules", "def"]
        )
        self.assertEqual(r["summary"]["proofs_excluded"], 1)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_trusted_literals_and_custom_quotation(self):
        self.check_card(trusted(CARD))
        self.check_edge(trusted(EDGE))
        self.assertEqual(
            [line for code, line, _ in locations(trusted(MODULO)) if code == "COR001"], [5, 6]
        )
        self.check_names(trusted(TAG_NAMES))
        invalid = trusted("import Lean.Data.Html\nopen Lean\ndef label : Html := html%{<p></q>}")
        self.assertIn(("COR006", 3), [(code, line) for code, line, _ in locations(invalid)])
        self.check_markup(trusted(MARKUP))
        r = trusted(CUSTOM)
        self.assertEqual(r["summary"]["units"], 3)
        self.assertEqual(r["summary"]["proofs_excluded"], 1)
        self.assertNotIn("COR005", [d["rule"] for d in r["findings"]])
        broken_proof = trusted(CUSTOM.replace("by rfl", "by exact False"))
        self.assertEqual(r["score"], broken_proof["score"])
        self.assertEqual(locations(r), locations(broken_proof))
        bad = trusted("def missing : Nat := (1")
        self.assertIn("COR006", [d["rule"] for d in bad["findings"]])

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

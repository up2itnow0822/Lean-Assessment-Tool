"""The dependency study must fail on partial, inconsistent or stale compiler output."""

import io
import json
import unittest
from contextlib import redirect_stdout

from tools import application_cases
from tools.domain_study import HELPERS, answers, cases, check, declarations, emit, fingerprint

FORMS = ["(k) = 7", "@Eq Nat k k", "k + 1 = 8", "keep k = 7"]


def sample(results):
    key = fingerprint(declarations(FORMS))
    return [
        json.dumps({"severity": "information", "data": f"{key} {i} {answer}"})
        for i, answer in enumerate(results)
    ]


class DomainStudy(unittest.TestCase):
    def test_generated_program(self):
        forms = list(dict.fromkeys(cases()))
        self.assertEqual(len(forms), 1534)
        source = emit(forms)
        self.assertEqual(source.count("def probe"), len(forms))
        self.assertIn("domain.hasLooseBVar 1", source)
        self.assertIn(fingerprint(declarations(forms)), source)
        self.assertNotIn("ARG", source)

    def test_projected_calls(self):
        forms = list(dict.fromkeys(application_cases.cases()))
        self.assertEqual(len(forms), 3792)
        study = emit(forms, HELPERS + application_cases.HELPERS)
        self.assertEqual(study.count("def probe"), len(forms))
        self.assertIn("id (a := k)", study)
        self.assertIn("let target := paired", study)
        self.assertIn("if False then 0 else if False then", study)
        self.assertNotEqual(
            fingerprint(declarations(forms)),
            fingerprint(declarations(forms, HELPERS + application_cases.HELPERS)),
        )

    def test_agreement_and_a_disagreement(self):
        rows = ["true", "false", "true", "true"]
        with redirect_stdout(io.StringIO()) as out:
            self.assertTrue(check(FORMS, reversed(sample(rows))))
        self.assertEqual(json.loads(out.getvalue())["dependent"], 3)
        rows[0] = "false"
        with redirect_stdout(io.StringIO()) as out:
            self.assertFalse(check(FORMS, sample(rows)))
        self.assertEqual(
            json.loads(out.getvalue())["mismatches"], [{"expression": FORMS[0], "expected": False}]
        )

    def test_partial_or_inconsistent_replies(self):
        key = fingerprint(declarations(FORMS))
        messages = sample(["true", "false", "true", "true"])
        for reply in (
            messages[:-1],
            [*messages, messages[0]],
            [*messages, json.dumps({"severity": "error", "data": "compiler error"})],
            [*messages, json.dumps({"severity": "information", "data": f"{key} 4 true"})],
            sample(["true", "false", "false", "unknown"]),
            [line.replace(key, "stale") for line in messages],
        ):
            with self.subTest(reply=reply), self.assertRaises(ValueError):
                answers(reply, key, len(messages))

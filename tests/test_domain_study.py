"""The dependency study must fail on partial, inconsistent or stale compiler output."""

import io
import json
import unittest
from contextlib import redirect_stdout

from tools import application_cases, branch_cases, inference_cases, number_cases
from tools.domain_study import (
    HELPERS,
    answers,
    batched_differences,
    cases,
    check,
    declarations,
    differences,
    emit,
    fingerprint,
)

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

    def test_core_methods_still_propagate_element_types(self):
        # Checked against Lean. An untyped index does not leave the
        # element type open when the collection already fixes it.
        pairs = (
            "(if True then (List.getD (fallback := 7) (i := 0) (as := [X])) else k) = 7",
            "(if True then (@Array.getD _ #[X] 0 7) else k) = 7",
            "(if True then (@Option.getD _ (some X) 0) else k) = 7",
            "(if True then (List.headD [X] 0) else k) = 7",
            "(if True then (List.getLastD [X] 0) else k) = 7",
        )
        forms = [p.replace("X", value) for p in pairs for value in ("7", "(7:Nat)")]
        expected = {i: i % 2 == 0 for i in range(len(forms))}
        self.assertEqual(list(differences(declarations(forms), expected)), [])

    def test_numeric_comparison(self):
        values = list(number_cases.cases())
        self.assertEqual(len(values), 3532)
        self.assertEqual(len(set(values)), len(values))
        self.assertEqual(len(set(cases()) | set(application_cases.cases()) | set(values)), 8819)
        self.assertIn("(if False then id (a := 0) else k) = 7", values)
        self.assertIn("(if False then @id Nat 0 else k) = 7", values)
        self.assertIn("(let f v := (v) = 7; f (v := k))", values)

    def test_grouped_inputs_and_operators(self):
        forms = list(inference_cases.cases())
        self.assertEqual(len(forms), 3728)
        self.assertEqual(len(set(forms)), len(forms))
        earlier = set(cases()) | set(application_cases.cases()) | set(number_cases.cases())
        self.assertEqual(len(earlier.union(forms)), 12538)
        self.assertIn("(if True then ((fun (x : _) => x) 7) else k) = 7", forms)
        self.assertIn("(if True then (7 ^ (7 : Nat)) else k) = 7", forms)
        self.assertIn("(show _ from k) = 7", forms)

    def test_patterns_and_local_functions(self):
        forms = list(branch_cases.cases())
        self.assertEqual(len(forms), 8972)
        self.assertEqual(len(set(forms)), len(forms))
        previous = (
            set(cases())
            | set(application_cases.cases())
            | set(number_cases.cases())
            | set(inference_cases.cases())
        )
        self.assertEqual(len(previous.union(forms)), 21500)
        self.assertIn("(match PLift.up k with | ⟨m⟩ => m) = 7", forms)
        self.assertIn("(let f := fun x => (x.succ) = (7:Nat); f k)", forms)
        self.assertIn("((fun x => Eq (x+1) (7:Nat)) k)", forms)
        self.assertIn("(if True then (Id.run do let p: _ := 7; return p.succ) else k) = 7", forms)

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

    def test_original_index_after_batch_boundaries(self):
        expected = dict(enumerate([True, False, True, True]))
        for size in [1, 2, 3, 4]:
            self.assertEqual(list(batched_differences(FORMS, HELPERS, expected, size)), [])
            incorrect = expected | {3: False}
            self.assertEqual(list(batched_differences(FORMS, HELPERS, incorrect, size)), [3])
        with self.assertRaises(ValueError):
            list(batched_differences(FORMS, HELPERS, expected, 0))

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

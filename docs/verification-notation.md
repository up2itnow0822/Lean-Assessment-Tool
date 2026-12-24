# v1.18 · Is the missing term a program or a proof?

In the [example](judgments.md), `12 fits 16` is a proposition.
The expression `String audited 12 fits 16` is a type whose values
must carry a string. Only the second `sorry` is a missing program.
The installed CLI found it on line 10 in both modes. Supplying a
value raised the score from 69 to 100. Replacing the proof on line
8 with three lines of tactics left the score at 100.

## The classroom result

We [labelled 97 occurrences](evidence/v1.17-course.json) before
reviewing 25 Lean files from [UC San Diego CSE 230](https://github.com/ucsd-cse230/wi25/tree/c3547c8f87c81e7060069d846e79ae2fca358129/code).
Of these, ten needed a program, 82 needed a proof and five were in
comments. The same inputs went through the [installed v1.18
wheel](evidence/v1.18-course.json). No course code was compiled or run.

| Measure | v1.17 | v1.18 |
| --- | ---: | ---: |
| Programs correctly reported as unfinished | 10 | 10 |
| Proofs incorrectly reported as unfinished | 1 | 0 |
| Previously scored anonymous proofs still in scope | 6 | 0 |
| Excluded proofs across the 25 files | 349 | 355 |
| Errors remaining after replacing the ten values | 1 | 0 |
| Score after those replacements | 69 | 95 |

Changing the marked proof terms left all six dimensions, all 606
finding identities and the comparison gate unchanged. We separately
[changed the six anonymous proofs](evidence/v1.18-judgments.json),
including five completed ones. There were no new findings. Rewriting
the ten missing **program** values as `by exact sorry` still gave ten
errors, now with different local context. Replacing them with concrete
expressions resolved exactly ten findings. A fresh error gate passed.
Those expressions test hole detection. They do not establish that
the exercises are solved.

Each of the five project states was also submitted through Chromium
at 320 and 1,366 pixels. The selected paths, source edits, scores and
findings agreed with the CLI. We checked working copies and reopened
all ten JSON reports offline. The [short example](judgments.md) had
six more interactive runs and six standalone HTML replays. Browser
policy blocked direct file URLs in this environment. We loaded the
exported HTML into memory with networking disabled.

## How far does the evidence reach?

The [measurement record](evidence/v1.18-notation.json) separates
the tests and records exact input and output hashes.

- Lean accepted 1,412 expressions from a generated set, split evenly
  between proofs and data. Source mode found the 706 missing values
  and excluded all 706 proofs at the expected lines. The 208 rejected
  expressions were left out of the agreement measure.
- Another author labelled 24 examples without seeing the assessor.
  Lean accepted every stated sort and rejected each opposite sort.
  Source and trusted CLI review agreed on the twelve program holes
  and twelve proof ranges.
- Both installed modes and a run from the source tree covered 75
  more small programs. Their gates and hole locations matched.
  These checks overlap with the code review. The totals are separate.
- In a single project review of 2,701 files from Init, Std and Lean,
  all 11,973 explicit imports and 7,077 program links matched the
  reference. Of 122,136 compiler records, 86,277 had directly comparable
  names. All 38,005 program and 48,272 proof labels in that group
  matched. The other 35,859 records have generated names or different
  spellings.
- We scanned 9,246 source files individually and examined every
  changed file against v1.17. Four proofs left the program set,
  including a CSLib modal judgment. A dependent pair and two `Id Nat`
  functions entered it. Only six files changed. Three links and
  three invalid UTF-8 fixtures were skipped. See the [source
  inventory](sources.md) for the release archive substitution.

These are results on specified samples. A source review can still
misclassify a declaration, especially with user-defined parsers,
unseen imported notation and overloads. Check **Scope** first.
[Compiler review](guide.md#trusted-compiler-review) can run project
code. Use it only with trusted inputs.

## Release checks

The [reviewers](evidence/v1.18-reviews.json) verified all 347 files at
`74c3453`. Twelve code observations and one responsiveness issue were
addressed across six candidates. A shared notation prefix used to
trigger repeated scans of the same names. Each of 105 measured binder
scans now built its index once. All 130 additional expression
classifications matched Lean. Changing 88 proof bodies preserved
scores, findings and gates.

Chromium opened 275 distinct reports from 19 versions at
both widths. Each of 550 JSON downloads preserved the original
bytes. This included source and trusted reports and failing gates.

The [release checks](evidence/v1.18-release.json) passed 459 unit
and integration tests, 52 browser tests and 59 acceptance checks
covering all 57 requirements. All six local preflight checks passed.
The 80 packaged files matched the reviewed revision. Python 3.11,
3.12 and 3.13 produced identical sample reports. We verified rollback
to v1.17 and upgrade to v1.18. These checks provide local evidence.
See the [merge policy](../CONTRIBUTING.md#github-merge-policy) for separate GitHub checks.

Next, [v1.19 checks possible moves and explains scoring policies](verification-refactors.md).

# v1.16 · Finding the line worth changing

A campus printer should apply its discount starting at 100 printed
pages. Two submissions waited until the count exceeded 100. Source
review gave each **98 out of 100**. Lean ran the supplied examples,
caught the boundary error and brought each score down to **69**.
A high source score leaves behavior untested.

This review used the [installed release](evidence/v1.16-release.json)
built from `0a6e0d5`, Python 3.12 and Lean 4.38.0-rc2. The executable
checks ran only on trusted examples. The browser and default CLI kept
the inputs inert. See [how to review a suggestion](branches.md).

## A classroom exercise

An independent author wrote the assignment, five submissions, answer
key, expected locations and score predictions before running the
assessor. Two pairs differ only in proofs. We repeated the
[original assessment](evidence/v1.15-campus.json) with the
[same inputs and key](evidence/v1.16-campus.json).

| Submission | Source score | Trusted score | Source findings | Trusted findings |
| --- | ---: | ---: | ---: | ---: |
| Complete | 100 | 100 | 0 | 0 |
| Complete, different proofs | 100 | 100 | 0 | 0 |
| Faults in six dimensions | 98 | 69 | 6 | 7 |
| Same faults, different proofs | 98 | 69 | 6 | 7 |
| Repaired | 100 | 100 | 0 | 0 |

Source review flagged a partial read, a redundant Boolean branch,
spacing, an unsafe declaration, missing documentation and a cohesion
issue. Trusted review also reported the failed assertion on line 68.
All locations matched the key, including the opening `if` on line 32
at column 3. The previous version pointed to column 28. The key left
the failed assertion's declaration blank. Both affected reports
identify it as `#guard` so the error stays with its check.

We then ran 256 independently calculated price checks per submission.
Each run covered 144 cases below 100 printed pages, 64 at the threshold
and 48 above it. Both faulty submissions failed all 64 threshold cases.
The other 1,152 results matched the expected prices. Source review
counted these checks. Trusted review identified the exact failing
lines. This exercise tests one specification and its known variations.

## Following the suggested change

In six [control programs](evidence/v1.16-branches.json), both modes
identified the 25 expected simplification sites. We checked the rule,
line, column, end column and highlighted text, including the SARIF
region and paths in the human-readable reports. In a separate live
editor check all six selections landed on `if`, including two on line
29 at columns 3 and 7. All seven previous findings in that example
kept their identifiers. The comparison showed no new or resolved
findings from moving the highlights alone.

Shortening three programs preserved the answers to 46 executable
checks. There can still be other work to do. Lean identified unused
parameters after the changes to `shown`, `fee` and `due`. Lean also
warned when parameters named `true` and `false` resembled Boolean
constructors. Replacing a caller's parameter with a constructor can
change the result.

## Values beside proofs

We marked each missing number before assessment. The exercises then
used the same `sorry` spelling for values and proofs. We changed only
proof terms, reassessed against the previous report, then supplied
the missing values. Source and trusted modes found the same locations
at every step, including sites shifted by longer proof text.

| Exercise | Missing values per mode | Initial score | Score after proof changes | Final score, source / trusted |
| --- | ---: | ---: | ---: | ---: |
| Returned functions and callbacks | 19 | 69 | 69 | 100 / 100 |
| Nested pairs | 13 | 69 | 69 | 100 / 99 |
| Methods, equations and tactics | 26 | 67 | 67 | 97 / 97 |
| Inputs, aliases and shared steps | 29 | 67 | 67 | 97 / 97 |
| Explicit types and dependent branches | 32 | 67 | 67 | 97 / 97 |

The 119 missing values survived proof-only changes with no new or
resolved findings. The error gate with a baseline passed because no
new errors had appeared. After the repairs all 119 errors cleared.
Trusted Lean ran 82 executable assertions before the proof changes,
82 after them and 177 after the repairs. The extra point deducted
from the repaired nested pairs came from Lean detecting the unused
parameter `c` in `folded`. We checked 390 exports across the classroom,
price, simplification and value exercises.

## Standard library and individual files

We compared [the library results](evidence/v1.16-library.json) with
v1.15. The project review covered 2,701 files in Init, Std and Lean.
All 11,973 explicit imports and the 7,077 links between selected
program files agreed with the Lean header check. All 38,005 program
and 48,272 proof locations selected for comparison agreed with the
compiler. That leaves 35,859 generated or differently spelled
records outside the comparison.

The tool retained all 32,607 previous findings. Four moved to the
start of their conditionals. It added four clarity notices in
CommSemiringAdapter and CommSolver and a Boolean simplification at
line 109 of NameMangling. In CNF it excluded a larger proof term.
In Bounded it restored a tactic that returns a natural number.
The combined report still marks 980 regions uncertain.

We also assessed 9,391 files individually from Lean, CSLib, the
reference manual and *Functional Programming in Lean*. The results
changed in 41 files. Total program and proof declaration counts stayed
fixed. There were 28 more lines of program code, 25 more embedded
exclusions and 43 fewer uncertain regions. Two findings in
`letRecCapturedProof.lean` changed identifiers as the program text
used for comparison changed. Both rules and locations stayed the same.
A baseline can therefore show a resolved and a new finding at the
same location after an upgrade.

Seven Init and Std files had 19 changes to embedded proof ranges in
the individual runs. Of 15 added ranges, twelve were inside proof
terms reported by Lean and three were individual proof steps.
Two old ranges now sit inside larger proofs. The other two were
data-producing tactics. We read the changed regions in three CSLib
files and 20 compiler fixtures without executing those files.

We repeated the assessment after replacing 477 recognized `↦` lambda
arrows in 145 files with `=>` in memory. All scores, counts, proof
line ranges and declarations agreed. Two long-line notices on lines
with an arrow stayed at column 101, where the configured limit is
exceeded. Every other finding aligned after allowing for the extra
character.

## Review and installation

[Two independent reviewers](evidence/v1.16-reviews.json) checked the
source revision and archive. Their earlier reports called out nested
conditions, data hidden inside proofs and proof arguments exposed as
values. After the repairs the code review passed 13 more value checks
and eight executable assertions. The security review repeated 21
targeted tests. Three equivalent proof forms scored 99 in both modes.
The proof marker remained absent from all 30 exports.

[Local release verification](evidence/v1.16-release.json) passed
429 automated tests, 44 browser tests, 54 Anvil acceptance checks
covering 52 requirements and six preflight checks. The demo reports
matched byte for byte on Python 3.11, 3.12 and 3.13. Downgrade and
upgrade preserved the expected demo results. GitHub refused repository
creation. No remote checks or merges took place.

At both 1,366 and 320 pixels wide the offline viewer reopened 126
reports from 17 versions, including 54 trusted reports and 32 failed
gates. All 252 downloads preserved the original JSON bytes, scores
and gates. The largest input was 46,867,975 bytes. No page errors,
horizontal overflow or unexpected network requests were observed.

## Reproduce the programming checks

Use the [development prerequisites](../CONTRIBUTING.md) and a
trusted checkout. These commands include the regression cases,
compiler comparison and editor selection. The original classroom
holdout is recorded by its checksums and results. The tests below use
separate examples that ship in the repository.

```sh
python3 -m unittest -v tests.test_simplification tests.test_lambda_arrows
python3 -m unittest -v tests.test_pair_fields tests.test_lambda_results
python3 -m unittest -v tests.test_returned_branches tests.test_branch_outputs
python3 -m unittest -v tests.test_typed_results tests.test_direct_inputs
python3 -m unittest -v tools.browser_layout.ClassroomTests.test_edit_nested_conditions_at_their_respective_starts
python3 -m tools.library_study --trusted-reference /path/to/lean4-4.38.0-rc2
```

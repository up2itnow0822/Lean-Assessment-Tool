# v1.14 · Program inputs and score thresholds

A stock check can take both a quantity and evidence that the quantity
is available. A missing quantity deserves a finding. Editing just the
evidence should leave the grade unchanged. See the
[programmer’s guide](function-inputs.md) for a short example and
[investigation notes](input-development.md) for cases that held up
earlier builds.

The measurements below used the **installed v1.14.0 wheel** from
`0056626` with Lean 4.38.0-rc2. The [release record](evidence/v1.14-release.json)
identifies the wheel and Git revision. The [initial measurements](evidence/v1.13-inputs.json)
show what went wrong on the previous version.

## Warehouse operations

We calculated 24 answers independently for stock, placement, packing
and transfer operations. Lean checked all six answers in each of four
layouts. One or two files provided the definitions, with open or
qualified names. Each layout went through five stages. The source
command ran with an empty `PATH`. The compiler command ran only on
trusted exercises. These 40 assessments produced 200 reports.

| Stage in each layout | Score in both modes | Missing values | New errors | Resolved errors |
| --- | ---: | ---: | ---: | ---: |
| Complete | 100 | 0 | 0 | 0 |
| Leave proof inputs unfinished | 100 | 0 | 0 | 0 |
| Change how the proofs are written | 100 | 0 | 0 | 0 |
| Omit six program inputs | 69 | 6 | 6 | 0 |
| Repair the values with proofs unfinished | 100 | 0 | 0 | 6 |

Only the fourth stage failed the error gate. Every reported error had
the expected location, including in SARIF. The
[measurement record](evidence/v1.14-inputs.json) also covers the
following independent exercises.

## Arguments and delayed goals

| Exercise | Lean results checked | Missing program values found | Proof positions scored |
| --- | ---: | ---: | ---: |
| 30 signatures in 10 calling patterns | 300 | 752 / 752 | 0 / 392 |
| 16 standard operations in two calling styles | 32 | 34 / 34 | 0 / 34 |
| 144 definitions using delayed goals | 196 | 196 / 196 | 0 / 196 |

Each row gives the result for **each** mode. Both the fault and
proof-edit passes used the same missing program values. The tests
compared exact coordinates and checked the changes from the prior
report. An equal count alone could conceal a substitution.

The [direct call tests](../tests/test_direct_inputs.py) vary each
argument between a natural number and a proof for functions of one
through four arguments. They cover ordinary and qualified calls,
reordered named arguments, mixed named and positional arguments,
parentheses, both pipe directions, local shadowing, a shadowing
parameter and a local initializer. The complete calls produced all
300 expected answers. Repairing the values resolved 752 errors.
Editing only the proofs changed none of the 759 findings.

The [delayed goal tests](../tests/test_delayed_values.py) vary data
and proof fields from one through three, permute named cases and use
anonymous bullets. The matrix covers `where finally` and `by refine`.
The 144 definitions and 14 structures gave 131 scored units. The other
27 were proofs or proof structures. Correcting program values brought
the score from 69 back to 99. Twenty-six other findings remained.
Proof edits left all 222 findings unchanged when the values were missing.

[Additional controls](evidence/v1.14-cross-checks.json) reversed
the field order and combined delayed goals with `try … finally`.
The two programs had four and five missing values respectively.
Leaving only proof holes produced zero errors. A second control
reported the exact two missing values at lines 17 and 27 through a
proof edit and resolved both after repair.

## How well do these results transfer?

### Whole library

The installed CLI read all 2,701 files in the Init, Std and Lean
trees and their three root modules as one project. It recorded
11,973 explicit imports and 7,077 direct links between program files.
Both lists agreed with the compiler inventory. The
[library comparison](evidence/v1.14-library.json) matched 38,005
programs and 48,272 proofs at comparable declaration locations.
It left 35,859 differently spelled or generated records out of that
comparison. It does not establish correctness of every nested term.

The report had 40,104 program units and 48,381 excluded proof
declarations. It marked 994 regions uncertain. Relative to v1.13,
79 prior findings disappeared and four appeared when compared by
path, rule, exact position and severity. The new findings identify
repeated signed-integer implementations in `Init/Data/SInt/Basic.lean`.
An edit to the projected body can change a fingerprint while leaving
the location and rule intact. These figures compare locations.

### Deferred proofs and ordinary cleanup

Lean parsed 109 selected files. There were 20 delayed clauses
covering 33 proof goals and 123 ordinary cleanup actions. Four
other syntax occurrences had no corresponding executable action.
Both modes retained all 123 cleanup actions.

| Scope | v1.13 source | v1.14 source | v1.14 trusted |
| --- | ---: | ---: | ---: |
| Proof clauses fully excluded | 0 / 20 | 16 / 20 | 20 / 20 |
| Tokens remaining in those clauses | 673 | 172 | 0 |
| Lines containing remaining tokens | 127 | 37 | 0 |

The four residual clauses in source mode occur in
`Init/Data/Iterators/Combinators/Monadic/ULift.lean` and
`Init/Data/Range/Polymorphic/RangeIterator.lean`. Their coordinates
are in the library comparison. Use the compiler on trusted code when
a delayed clause affects a decision.

We separately elaborated all 257 files with new embedded
exclusions plus the selected files containing `finally`. This gave 349
distinct files. Of the 1,846 new ranges, 1,831 fell wholly inside
compiler-identified proof terms. The remaining 15 added just `where`
before such a term. The comparison left no unmatched range.
There were no compiler errors. Lean left 7 commands unclassified
in 6 files. The library record lists those files. These figures
cover the selected changes relative to v1.13.

### Individual files and synthetic argument tests

We also scanned 9,391 files **separately**, including 9,246 readable
Lean files from the three source collections and 145 from the
functional programming textbook. A single-file scan cannot see all
the definitions in a project. The [comparison with v1.13](evidence/v1.14-cross-checks.json)
shows 205 removed findings and no additions at the recorded granularity
of file, declaration, rule and line. In 22 files, Lean independently
identified the 25 newly excluded declarations and all 32 removed
placeholder sites as proofs. One upstream message assertion depended
on warning order when elaboration was forced to run synchronously.
The file passed in the default mode. The two runs agreed on the proof
at line 25, column 72.

A separate [positional experiment](function-inputs.md#how-often-does-source-review-identify-the-proof-inputs)
used 23,948 written signatures in 1,744 files. The four call patterns
kept all 225,053 data positions visible. They left 342 of 5,060 proof
positions visible. These are repeated, synthetic uses of the same
signatures. The counts locate potential errors. The frequency of errors
in user projects remains unknown. The generated calls were never executed.

## Arithmetic and prior reports

For each of ten half deductions and both neighbouring program sizes
we compared the installed CLI with independent rational arithmetic.
Both modes agreed at all 30 sizes. In v1.13 seven of the ten exact
ties failed their minimum grade in both modes. In v1.14 all ten passed.
[The regression suite](../tests/test_exact_scoring.py) also checks
weighted means just above, at and below a tie.

We independently recalculated the published rubric using decimal
arithmetic on 154 reports containing 38,326 findings. This covered
14,508 dimension scores, 2,418 weighted means, 161 half deductions,
38 half means and 154 gate decisions. The 28 expected gate failures
matched. All 153 available standalone HTML reports contained the
same results as the JSON files. The large library scan produced JSON
only.

Chromium opened 64 distinct saved reports from versions 1.0–1.14
on desktop and mobile widths with the browser offline. All 128 views
showed the stored score, dimension values and gate outcome. Each
JSON download matched its original bytes. This includes all 14
old failed gates from the ten tie cases in two modes. No extra
network request, page error or page-level horizontal overflow occurred.

## Release checks

The [independent reviews](evidence/v1.14-reviews.json) covered the
same 282-file source archive. The code reviewer checked 291 locations
across 42 programs in both modes. The security reviewer checked nine
pairs and one further source case. No proof-only marker occurred in
the reviewers’ 125 exports. The wheel matched all 66 package files.

The full run passed 374 automated tests and 43 browser tests with
no skips. Anvil passed 47 acceptance checks covering all 45 requirements
and all six local release checks. The isolated installation read the
committed tree. Python 3.11, 3.12 and 3.13 reproduced the five reports.
The rollback to v1.13 and upgrade back to v1.14 both succeeded.
GitHub repository creation remained blocked, so these are local results.

For targeted reproduction, install the prerequisites in the
[developer guide](../CONTRIBUTING.md), then run these commands from
the project root. Only use a trusted official source checkout.

```sh
python3 -m unittest -v tests.test_direct_inputs tests.test_delayed_values tests.test_exact_scoring
python3 -m unittest -v tests.test_arguments_explicit tests.test_section_inputs tests.test_captured_inputs tests.test_domain_inputs tests.test_return_inputs
python3 -m tools.input_coverage --trusted-reference /path/to/lean4-4.38.0-rc2
```

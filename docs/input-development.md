# Function inputs and deferred goals during v1.14 development

The [operating study](evidence/v1.13-inputs.json) established the
earlier results. This log records findings that changed the implementation
before acceptance. The [worked examples](function-inputs.md) explain the
intended behavior.

## First candidate

On `6544228` all 61 package files matched the source. The 339 automated
tests and the security check passed. The quality gate found a circular
type dependency and several complex functions. We held the candidate,
separated the binder reader's interface from the name resolver and
reduced the work done in each parsing step.

## Independent review of `9e0866c`

The source archive matched SHA-256
`7b210ae1e282477d8bc3bcf04ab8207a580f52538e6bea8d5dd24a097e684fdb`.
Both reviewers requested changes. They compared real Lean input with
the scanner and trusted compiler results.

| Example | Earlier effect | Correction |
| --- | --- | --- |
| `Load.mk ?n (checked := ?ok)` | The first positional value filled a proof field. | Reserve named slots before matching positional inputs. |
| `case ok \| units => exact sorry` | A proof goal hid the shared value. | Keep a step that also supplies data. |
| A completed inner `by refine` before an outer bullet | An earlier placeholder displaced the later goal. | Separate placeholders owned by each refinement. |
| A typed local list or lambda parameter | A method's proof was graded and a proof identifier reached an excerpt. | Look up the receiver in its local scope. Verify redaction in the report. |
| Named inputs to local helpers | A proof was charged as a missing input. | Use the same slot matching as direct calls. |
| A local `let` before a record result | Proofs could be charged or missing data overlooked. | Follow the result type through the binding. |

The security review found no high or critical issues. The two
medium-severity issues affected the assessment and local reports.

## Rechecking the changes

An initial comparison matched 18 of 19 reviewer programs. Lean rejected
one example because it reused the name `inline`. A fresh name revealed
that a second case had been written inside the first case's tactic
sequence. We retained both negative controls, parenthesized the cases
individually and ran Lean again. The corrected program supplied nine
missing values and both modes found all nine. Across the 19 valid
programs, source review now matches the 33 expected data positions.

The permanent [local binding tests](../tests/test_local_results.py)
include these patterns and two namespaces defining a type with the same
short name and different method signatures. They exercise 89 expected
data positions per revision. Both modes must keep the score and every
finding under proof-only edits and omit the proof identifier from the
report. The answer key is generated before replacing the data and proof
markers with identical Lean tokens.

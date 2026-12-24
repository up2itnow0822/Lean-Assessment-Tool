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

## Independent review of `ca48034`

The archive SHA-256 was
`6471111f1eeb853e21f408a650a4e5a3726a7e43826fe1bb9f26e265368343bf`.
Both reviewers held the candidate. A complete tactic in a proof
argument could shift the next bullet. In the following program only the
second field is unfinished. Its error belongs on the last line.

```lean
structure Port where
  usable : True
  number : Nat

def socket : Port := by
  refine ⟨(by refine ?_; exact trivial), ?_⟩
  · exact sorry
```

In another example the source scan graded three of twelve
`List.head` proof arguments. Changing the first proof could put one of
its local names in an excerpt. The trusted scan correctly excluded all
twelve. Neither reviewer found a high or critical security issue.

The correction keeps the holes of a nested tactic inside that tactic.
It indexes visible local signatures and visits calls in source order.
The name to the right of `let xs := xs.head h` still refers to the
earlier list. A sequence of bindings shares its end, and a binding
inside a `do` branch expires when the branch ends. This avoids scanning
the rest of a function separately for each receiver. The traversal
budget and the default compiler limits stay unchanged.

### Checks on the revised working copy

- All 21 valid reviewer fixtures matched the 48 expected value
  positions in source review. The earlier 19 comparisons still passed.
- Separate probes with repeated names matched Lean on all 183 value
  positions. Interleaved actions matched all 192. The probes exposed
  22 extra errors each before the corrections.
- The [regression tests](../tests/test_call_index.py) cover proof edits
  in five exports, nested `refine` and `refine'`, method receivers,
  rebindings and branch exits. A short proof-only change keeps the
  original 100. The 65-line function keeps an existing clarity
  observation and scores 99 in both revisions.
- Source tests reach 640 typed bindings per function. A separate Lean
  run on the three largest functions required higher limits for that
  test file. Lean accepted the declarations with the expected warnings
  for `sorry`. The routine tests use smaller compiler comparisons.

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

## Checking `aa4c837` against the library

Both independent reviewers cleared this candidate. All 347 automated
tests, 43 browser checks and 43 acceptance checks passed. A separate
comparison with compiler ranges across 345 files still found **18
incorrect exclusions** among 1,817 new ranges. We held the release.

* In [Bitblast.lean](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Data/BitVec/Bitblast.lean#L2505),
  the width in `0#(0 * w)` belongs to the literal. The scan excluded
  `#` instead of the proof after the literal. The
  [two forms of bit vector notation](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Data/BitVec/Basic.lean#L177-L191)
  take a width after `#` and evidence of a bound after `#'`.
* In [Nat/Lemmas.lean](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Data/Nat/Lemmas.lean#L1946),
  `@decidable_of_iff` takes an extra implicit input. The proposition
  was mistaken for the proof of equivalence. See the
  [signature](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/PropLemmas.lean#L684)
  and [Lean's implicit binder rules](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/AutoBound.lean#L17).
* In [DHashMap/Internal/Model.lean](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Std/Data/DHashMap/Internal/Model.lean#L278),
  the scanner split `m.1.buckets` in 16 calls and lost the last
  projection. The proof is `m.2`, which follows the entire argument.

The corrected scanner reads a complete argument before advancing to the
next one. A follow-up comparison found a shadowed section parameter in
[the definition of Fin.ofNat](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Data/Fin/Basic.lean#L54).
Accounting for shadowing restored the queue position `place` in
[Broadcast.lean](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Std/Sync/Broadcast.lean#L219).

We checked the two new sets of [explicit calls](../tests/test_arguments_explicit.py)
and [section variables](../tests/test_section_inputs.py) with Lean
directly. The sets contain 328 program positions and 179 proof positions.
Lean accepted both proof variants of each set with the expected `sorry`
warnings. The tests compare exact locations and scores under these edits.
They also check two imported signatures, repairs and partial editor input.

## Independent review of `e4f7e47`

The reviewers verified all 277 files of archive SHA-256
`51214cb0ce1c5a72b7f77e4facde83980e38fb3b346d65a18f930d02d649fa55`.
All 63 newly excluded ranges in the library comparison were within
compiler proof ranges. The reviewers still found a problem with
section variables in original Lean programs.

```lean
section
variable (shipment : Nat)
def weigh (load : Nat) (_checked : True) (fee : Nat) : Nat :=
  let subtotal := shipment + load
  subtotal + fee
end

def measured : Nat := weigh 12 sorry trivial 3
```

Lean gives `weigh` four inputs. The earlier scanner counted three
because it skipped names in bodies containing local declarations.
This hid the missing load. With the load repaired, changing only
the proof could take the overall score from 100 to 69 and put a
proof identifier into a report. Conversely, it counted a named
argument or field label such as `shipment := 12` as a reference.

The revised scanner follows the bindings inside each body. A name in
an initializer can refer to an outer parameter. A local name can then
hide it until the end of its scope. Even if a local proof is the only
place using a section variable, Lean can add a parameter. For this
decision the scanner retains the captured name. The proof text stays
outside the measurements.

The source replay now matches all 265 expected locations across 33
reviewer files. Previously 26 files matched and a proof marker reached
an excerpt. The [expanded cases](../tests/test_captured_inputs.py)
also compare names in dependent types, conditional hypotheses, loop
bodies and tuple patterns. Lean's printed signatures confirm that 51
of the 92 definitions take the extra argument. Both proof variants
have 235 data positions and 92 proof positions.

## Independent review of `4af48b1`

The reviewers matched all 279 files to the archive with SHA-256
`f835aa9bcdeece2e0ae666d42b7d9dbbae19b898019cba4622db8a01b4a55b61`.
All preceding examples passed. Two new controls showed why a name
match alone cannot establish that a function uses a section parameter.

* In `(_ok : ∀ offset : Nat, offset = offset)` the two uses of
  `offset` are bound inside the proposition. In `(_ok : ∀ n : Nat,
  n = offset)` the last name can come from the enclosing section.
* In `refine ⟨?offset, ?total⟩`, `case offset` names a goal.
  Inside `case total => exact offset + x`, `offset` can refer to
  the outer variable. Renaming just a goal must leave the score intact.

Both errors changed which input was graded. In the paired examples
they could also leave a proof name visible in an excerpt. The earlier
version passed 33 of 41 files. Three reports contained the marker.
The revised source pass keeps all 276 expected error positions across
the 41 files and no markers.

The [new tests](../tests/test_domain_inputs.py) exercise 46 parameter
types, 23 delayed goal examples, 11 defaults and local expressions,
and 12 tactic patterns. Lean accepted both variants of the 92
declarations. They have 228 missing program values and 92 proof
arguments each. A separate invoice example checks a renamed binder
and goal, five exports, a comparison, two repairs and two `#guard`
results. Lean's [binder elaborator](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Binders.lean#L106-L124)
also explains why the scanner treats an ordinary default expression
and a tactic saved for the call site differently.

## Independent review of `deddb14`

The 281-file archive had SHA-256
`edbd88d857cb0ed194868bdddf372f39b671fbb27988565b0f843a683b0480d2`.
The security review cleared all earlier concerns and checked 140
exports. The code review found a different scope error in this form.

```lean
section
variable (zone : Nat)
def delivery (x : Nat) (_ok : True) : (zone : Nat) → Nat :=
  fun hops => x + zone + hops
end
```

The name before the arrow scopes over the result type. The function
body binds `hops`. Its `zone` comes from the section. Lean accepts
`delivery 3 4 trivial 1` and returns 8. Renaming the binder before the
arrow has no effect. In the earlier scanner, that rename could change
which argument was omitted, and proof text could appear in the report.

Only the parameters written before the result type now bind names in
the body. The [return type tests](../tests/test_return_inputs.py) cover
120 combinations of types and implementations and 12 dependent and
pattern-based cases. The old and new scans each reported 384 errors on
the first group, but only the new locations matched the answer key.
The two groups together cover 427 data and 132 proof positions. The
revised scanner also matched 292 expected locations across all 50
reviewer examples, up from 48 matching files.

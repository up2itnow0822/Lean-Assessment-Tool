# Testing executable assertions and proof boundaries

These are the working notes from [v1.13](../GOAL.md). The commits
below record intermediate candidates and the reasons for further
testing before release.

- 2026-12-23 — Checked `#guard` in Lean's parser and evaluator. Probed
  actual command and proof ranges for ordinary, nested and failed checks.
  Record compiler failures without treating the presence or silence of an
  assertion as evidence of success. Keep the source path non-executing.

- 2026-12-23 — The first build located all 21 failures, retained them on
  the proof edit and resolved them after repair. A separate check around
  an invalid example revealed that a `#guard_msgs` mismatch could affect
  the preceding program. Isolated the diagnostic owner and confirmed that
  the unused parameter reappeared without a proof error. The standard
  parser independently matched 1,881 check positions in 135 files and
  1,561 files without assertions. Set 340 parser recovery files aside.

- 2026-12-23 — The first candidate `a8c8add` passed 258 tests and
  38 browser journeys. Its security reviewer confirmed no child processes
  or network calls in source mode and verified 25 exports. Independent
  code review found five issues. Lean can recover from an open parenthesis
  or a missing operand, split checks from following commands and accept
  a condition immediately after `#guard`. Indented wrappers can also be
  distinct from a neighboring definition. Reproduced each issue. Applied
  Lean's command positions and incomplete syntax information, separated
  command wrappers and added tests for each case and incomplete proofs.
  Hold the release pending repeat review of the new revision.

- 2026-12-23 — All 264 tests and 38 browser journeys passed on
  `988167b`. Both reviewers identified further cases. An unfinished
  group before an indented check or an adjacent underscore could put
  an assertion identifier in a neighboring excerpt. Lean could accept
  a following declaration on the same line or finish a proof inside
  an unclosed data expression. Addressed all four cases. A comparison
  over 9,391 sources also caught ordinary uses of `constant` in Lean's
  own implementation. Limited the new command boundaries to checks
  and preserved ordinary names. Recheck the revised candidate.

- 2026-12-23 — The third candidate `39d49cd` closed the reported
  cases. Both reviewers found further ambiguity in compact keywords
  and multiline operands. A change from one failing input to another
  could escape the new-error gate. Compared command names with Lean's
  Init token table, used full compiler ranges and separated ordinary
  operands from fixed directives. The revised implementation matched
  113 failures, identified all 113 changes and cleared all 113 after
  repair. It preserved 22 units in all six reviews. Repeat the full
  independent review before releasing.

- 2026-12-23 — Inspected a saved comparison at 320 pixels. The file
  label clipped the line number on all nine rows of the second page.
  Keep the line and column visible when the file name is shortened.
  Verified both checks on line 126 at columns 1 and 14 with a long path
  at four viewport widths. All five print cases also passed.

- 2026-12-23 — Candidate `78cf246` passed the code review. The security
  reviewer reproduced a local binding that looked like a declaration in
  source mode. Restrict ambiguous command names after assertions and
  preserve local names. In the resulting test, Lean emitted no error on
  13 false expressions containing `let rec`. A direct `#eval` returned
  false. Lean's evaluator skips a term when unassigned metavariables
  remain. Its term information exposed the unresolved local declaration.
  Add the evidence limit to this version without inventing a failure.

- 2026-12-23 — Review of `a37f32f` found the same skipped evaluation
  in `do` and data-producing `by`. The wrapper is generated, but the
  recursive declaration's name has an original source range. Its own
  placeholder type distinguishes data from a proof even when the local
  proof uses equations. Test mixed recursive groups, reject duplicate
  failure locations and keep finding counts visible alongside notices.

- 2026-12-23 — Held `c1142fc` after a test found an unclassified
  polymorphic helper. The two reviews also found changed regression
  identities for a renamed proof in a mutual group or after a pattern
  comma. Restore the universe levels Lean assigned to lifted constants.
  Use each helper's own range and proof type. Source checks now cover
  comma placement, proof references, shadowed callbacks and early
  rejection of a declaration. The five exercise files and their answer
  keys can be regenerated from `tools/assertion_study.py`.

- 2026-12-23 — Held `b0fafab` after review found that a proof with the
  same name as a callback could hide a missing argument. In source
  mode, the scanner also counted some wrapped proof bodies and missed
  a tactic producing a program value. Keep local parameters, branch
  binders and named arguments separate from proof uses. Check explicit
  and implicit separators against Lean and repeat the proof renames
  with a saved baseline.

- 2026-12-23 — Held `fa11860` after testing callbacks outside a proof's
  branch. Source review found 19 of 42 missing arguments when the
  callback and the proof shared a name. It found all 42 with distinct
  names. Track which expression owns an alternative or separator.
  A match can take multiple inputs, a tactic can own a match and a
  loop variable can stop hiding a proof at the end of the loop.

- 2026-12-23 — Held `02441e3` after review exposed a proof tactic
  counted as a program and a missed data argument inside a callback.
  Follow the scope of semicolons, commas and tactic alternatives.
  A comparison of 210 functions exposed two more cases involving a
  helper parameter and an inferred lambda. Check positional arguments
  and simple uses of explicitly typed local proofs through renames.

- 2026-12-23 — Held `d169a46` for false proof errors on grouped
  arrows, conditions, split arguments and reused names. Tested 45
  call contexts and found 102 extra reports among 630 functions.
  Fixed grouped heads, labeled branches, statement positions and the
  point at which a local name becomes visible. Both modes now match
  782 expected program positions and a separate set of 21 controls.
  The [generator](../tools/callback_study.py) reproduces nine versions.

- 2026-12-23 — Held `98551c3` despite 302 automated tests and 42
  browser checks passing. Review found that a piped proof, a local
  equation or the second function in a recursive group could receive
  a program error for a proof argument. Traced the operands through
  both pipe directions and read each helper's declared parameters.
  Both modes matched all 594 value positions across 315 pipe layouts
  and all 1,581 in 655 local definitions accepted by Lean.

- 2026-12-24 — Held `ebfa4d1` after the independent reviewers
  reproduced a lost `return sorry` after a piped proof, a local
  binding starting with a proof operand and a callback shadowed by a
  recursive group. Its 304 tests and 42 browser checks had all passed.
  Added [1,020 Lean programs](../tools/callback_boundaries.py) to check
  2,120 program locations. Compared the same inputs after proof edits
  and value repairs. Local proof calls now use the declared result type
  to keep the supplied proof and its name out of program excerpts.
- 2026-12-24 — Held `cb7945d` after 306 automated and 42 browser
  checks passed. The independent reviewers found a missed return after
  an inline `do`, grouping left in a proof call and shadowing by
  `where` helpers. Both modes now match 1,414 expected program sites
  in 1,164 [additional functions](../tests/test_helper_scopes.py).
  Separate examples check that an equality substitution inside a
  local proof does not turn that proof into a program expression.
- 2026-12-24 — Held `55ae046` despite 308 automated tests and 42
  browser checks. A multiline call inside a pure expression could
  lose a proof boundary. A trailing helper could also miss an earlier
  binding. Used [1,915 functions](../tools/callback_sequences.py) to
  exercise 2,259 program locations. The source and trusted modes
  retained every finding on proof edits. Lean accepted all repairs.
  An upstream benchmark then exposed a predicate and a data type
  named `Goal`. Source review now keeps the data argument and
  recognizes the applied predicate, aliases and relations.
- 2026-12-24 — Held `7914fef` after two reviewers found a default
  parameter regression and false alarms after a nested initializer.
  [Regression cases](../tests/test_call_conventions.py) compare overloaded
  data and predicate names, grouped arguments and two default syntaxes.
  In 632 further functions the previous scan charged 437 proof arguments.
  The revision kept the 1,179 expected program errors and excluded all
  437. The 2,701-file library report and the per-file summaries for all
  9,391 inputs stayed identical to the build under review.
- 2026-12-24 — Held `8c2ca56`. An independent review reproduced a
  missed `return sorry` after a multiline initializer, two false proof
  errors on `first` and a default with an inferred type. Built
  [overload and layout tests](../tools/callback_families.py). Across
  672 cases the earlier revision missed 48 program values and charged
  502 proofs. The corrected scanner and Lean agreed on all 704 program
  locations. Verified grouped arrows, defaults before required inputs,
  partial aliases, lambda shadowing and identifiers shared with tactics.
- 2026-12-24 — Held `b651259`. Independent review found an error on
  a proof argument after a sum broken across two lines. The expanded
  [layout study](../tools/callback_wrapping.py) exposed 210 such errors
  in 484 functions. The revised scanner matched all 484 program holes
  and excluded each proof. Recognizing bitwise operators as single
  tokens also removed nine spurious complexity warnings in Lean's
  library. All 86,277 selected declaration roles still matched Lean.
- 2026-12-24 — Held `a6b2627`. Independent review found five missed
  program holes after prefix notation such as `↑x`. Checked all 165
  leading and 89 trailing entries in [Lean’s standard term grammar](../tools/TermSymbols.lean).
  The [expanded study](../tests/test_term_boundaries.py) found 52 missed
  values in 304 calls. The update found every value in both modes.
  Verified 19 more program holes around early returns. Lean kept all
  seven unreachable-code warnings, including on braced sequences.

- 2026-12-24 — Held `ccf1183` after both reviewers found a skipped
  proof argument in a command that consumed the warning. One proof
  name reached an excerpt. Used the jump and the next action recorded
  by Lean to identify skipped code. Both reproductions now preserve
  the error gate after proof edits and omit the proof name in all five
  formats. The [new tests](../tests/test_suppressed_diagnostics.py) and a
  210-function study retained all 553 program locations in both modes.
  Replaying that input against the earlier wheel exposed 294 extra
  proof errors across six of the seven control flows. None remain.

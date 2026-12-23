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

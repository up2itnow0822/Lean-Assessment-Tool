# v1.19 · Did the issue move or did someone fix it?

A file disappears from a review. Its warnings disappear with it. A reviewer
needs to know whether to look for the same problem in another file.
[Possible moves](guide.md#possible-moves) offer a lead when a unique
observation and the surrounding program match. The new finding still
counts. A reviewer can follow the link without accepting it as a fix.

## What the gate does

We [built a small two-module Lake project](evidence/v1.19-lake.json)
four times. A computation beside a proof was unfinished. The CLI in
source mode and with `--trusted-lake` agreed in all four states. Each
comparison uses the preceding result in its own mode.

| Change | Result for COR001 | Score | Exit with `--fail-on error` |
| --- | --- | ---: | ---: |
| Start with one missing value | One error | 69 | 1 |
| Rewrite its neighbour's proof | Retained | 69 | 0 |
| Move the function to another file | New, with a possible move | 69 | 1 |
| Supply the missing value | No errors | 100 | 0 |

Changing the proof kept the identity of the problem. Moving the code
changed the path and therefore its identity. Only supplying the value
raised the score.

## How we checked the links

- We marked 60 warning positions on [28 controlled pairs](../tests/fixtures/moves.json).
  The [installed CLI](evidence/v1.19-moves.json) matched all 13 expected
  links in both directions. Sixteen pairs warranted no link. The cases
  include quoted names, copies, proof edits and changed constants.
- We checked [seven public changes](evidence/v1.19-refactors.json)
  in Batteries, import-graph, Lean and Verso. The 234 file snapshots
  comprise 62,904 lines. We compared raw declaration slices and observed
  locations independently of the new move keys. In the forward direction
  all 670 suggested pairs matched these controls. Of the earlier findings,
  648 were outside the new scope and 22 disappeared from files still in
  scope. Reversing the comparisons produced reciprocal links. The 4,940
  SARIF results checked kept their locations, tracking fingerprints and
  comparison states.
- We replayed [five smaller changes](evidence/v1.19-changes.json)
  in 30 CLI runs and 60 offline views. We checked the path labels and
  followed six links. In the [largest report](evidence/v1.19-viewer.json)
  we verified all 623 labels in saved JSON and standalone HTML at both
  320 and 1,366 pixels. We checked keyboard focus across page boundaries.
  The viewer also reopened 379 distinct reports from 21 versions at
  both widths and preserved the saved bytes.
- We [rechecked 9,246 readable inputs](evidence/v1.19-corpus.json)
  from the three source trees, file by file. With version, move keys and
  modifier lines set aside, the earlier scores, exclusions and findings
  were identical. The three invalid encodings and three links remain
  outside that count.

This verifies matching under the stated controls. Code may be copied,
renamed or used differently after a move. Matching source cannot establish
the author's intent or whether a dependency changed. The larger study
also exposed a separate scope error in a Verso document. See
[the next review](reviews.md#23--documents-inside-lean-programs--2026-12-24).

## Reading a score

The [policy study](evidence/v1.19-policies.json) used 141 files in three
public projects. Independent decimal calculations matched 1,085 score
results, including 41 rounding ties, 10 caps for errors and 275 unscored
cases. We checked all five outputs and 72 offline views, including print.

For example, LeanSearchClient scored 94 overall and 80 on formatting.
With a formatting floor of 80 it passed. With a floor of 81 it failed.
The policy and the two scores explain the decision even without access
to the original working directory.

## Release checks

[Independent reviews](evidence/v1.19-reviews.json) caught ambiguous
declaration positions and malformed links. Both reviewers cleared
`b8e952b`. The [local checks](evidence/v1.19-release.json) cover 481 Python
tests, 57 browser tests, 62 acceptance checks across 60 requirements,
six local preflight checks, Python 3.11–3.13 and an offline rollback
and upgrade. [GitHub's build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51650738673)
ran on the same revision. The [pull request](https://github.com/up2itnow0822/Lean-Assessment-Tool/pull/2)
merged after both registered checks passed and all feedback was resolved.

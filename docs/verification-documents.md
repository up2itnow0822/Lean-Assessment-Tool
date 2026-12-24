# Does the finding belong to the document or to the program?

In a [public Verso example](https://github.com/leanprover/verso/blob/2ff33510b422fd6f471e09c0c8ca76274dfecbd2/Main.lean#L27-L32),
the phrase “This is an example document” caused a program error. The
earlier scanner treated `example` as a Lean keyword. The score was 69
and the error gate failed. With 1.20 the score is 97, the five remaining
observations concern code, and the error gate passes.

[Try the Arrival example](documents.md). It has an unfinished value in
printed code, an unfinished theorem and one unfinished program. Fixing
line 18 raises the score from 69 to 99. Editing only the prose or the
proof leaves the repaired score unchanged.

## Checking the boundary

- We [marked 567 document starts](evidence/v1.20-documents.json) in 332
  files from two Verso snapshots and the supplied manual. We replaced
  each body with blank text and again with difficult examples. The
  program results stayed identical. This comparison covers the marked
  forms, including 275 terminal commands, 277 named documents, seven
  terminal expressions and eight bounded expressions.
- The first 18 original modules have 30 real unfinished computations,
  30 checks and 18 proofs. The earlier version missed four computations
  and reported five examples. Both installed modes now locate all 30
  by file, line and column, retain all 30 checks and exclude all 18 proofs.
- Those modules are part of a [132-file study](evidence/v1.20-scope.json).
  We compared reports with direct compiler runs in an isolated offline
  Lake project. Verso accepted 115 files. The others test damaged input,
  unsupported forms and two deliberately false guards. Only trusted
  mode reports the two failed assertions.
- A [second group](evidence/v1.20-bindings.json) covers 106 local
  bindings, quoted documents and separate command cases. The first
  GitHub review exposed two failures. On the first 38 cases the reviewed
  build missed 20 of 23 unfinished values and suggested three unwarranted
  branch simplifications. A folded syntax quotation may hide different
  document text. We skip equality advice in that case and still recognize
  identical ordinary quotations.

| Per assessment mode | Files | Lean accepted | Unfinished values located | Proofs excluded |
| --- | ---: | ---: | ---: | ---: |
| Document boundaries | 132 | 115 | 118 of 118 | 59 |
| Binding results and quoted pages | 106 | 102 | 75 of 75 | 3 |

Both modes reported zero extra errors on compiler-accepted files.
Lean may accept a `sorry` with a warning. The assessor treats one in
a program as an error. We keep malformed drafts in the location check
but separate them when counting extra errors.

## Where the program resumes

An initializer can span multiple lines. A `do` block can contain several
actions, a leading `+` can continue the previous line, and a final `!`
can finish an indexed read. We checked [92 operand positions](evidence/v1.20-operands.json)
combining 23 operators with four local contexts. A missing value in each
position failed the gate. Every repair passed. Repeating the same cases
in theorems produced 92 proof exclusions and no program errors.

[Ordinary names and proof aliases](evidence/v1.20-aliases.json) used
20 positions, three names and three local scopes. The 180 cases retained
360 program declarations and 180 checks. Both modes ran this matrix and
24 controls, including three incomplete programs. Rewriting a proof in
the comparison controls kept the same report bytes.

Across [9,246 readable source files](evidence/v1.20-corpus.json), the
score, finding locations, advice and proof counts stayed the same.
After setting aside the version field, 9,244 reports were identical.
In two files the scanner now ends three declarations before following
commands. Three move keys and two finding fingerprints changed. Review
both locations when comparing older reports. The three links and three
invalid encodings remain outside this count.

## Use and release checks

The [offline viewer study](evidence/v1.20-viewer.json) reopened
455 reports from 22 versions at 320 and 1,366 pixels.
We checked the status, accessible controls, unscored reports and exact
JSON round trips over 910 opens. The Arrival exercise included
keyboard navigation, revision, the working copy and saved HTML.

Both [independent reviewers](evidence/v1.20-reviews.json) cleared
`723d7a8` after rechecking scope and comparison changes. The
[local verification record](evidence/v1.20-release.json) covers
547 Python tests, 59 browser tests, 65 acceptance checks
across 62 requirements, six preflight checks, Python 3.11–3.13 and
an offline rollback and upgrade. [PR #3](https://github.com/up2itnow0822/Lean-Assessment-Tool/pull/3) merged
after [the reviewed build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51666902041) and the approval
check passed and all comments were resolved. The [protected branch
build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51670931989) verified the same tree.

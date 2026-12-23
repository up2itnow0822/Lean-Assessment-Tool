# Operating reviews

The review unit is the installed application. Every round uses new observations
and fresh external material. Local exercises and selected upstream projects do
not measure adoption, competitor quality or the prevalence of errors.

Continue to [round 10 and subsequent reviews](reviews.md).

## 1 · Repairing programs and recognizing predicates · 2026-12-23

**Installed version** 1.0.0, commit `5643784`. A second reviewer matched all 33
installed package files to the commit. Three prior browser defects and five prior
classifier defects stayed fixed. Four new Lean programs elaborated. In Chromium,
repairing a partial list lookup in one pasted file raised its score from 97 to
100. Repairing a pair of uploaded files raised the score from 96 to 99. Both
required resubmitting the whole program. The browser returned no comparison.
The CLI retained one finding and resolved one in the pair. Omitting the unchanged
file reported two resolved and +4 points. Its finding had simply gone unobserved.
The advice for a list head used an indexing example.

| New source-only input | Files | Program units | Proofs excluded | Findings |
| --- | ---: | ---: | ---: | ---: |
| [Batteries](https://github.com/leanprover-community/batteries/tree/68cbc0b79257c340e05a8f82ff891b647cd741b1) | 297 | 1,571 | 2,550 | 561 |
| [Lean samples](https://github.com/leanprover/lean4-samples/tree/c3690b7a51667cfe74a64a49b0057dbc42d8716a) | 146 | 155 | 131 | 210 |

BatteriesTest/conv_equals.lean yielded five false program holes in four examples
using predicate parameters. A separate twelve-declaration probe showed one
excluded proof in source mode and seven with Lean. The manual's
[quantifier rules](https://github.com/leanprover/reference-manual/blob/c5de194cbe05c59604de13f63a9845c8fd199091/Manual/BasicProps.lean#L202-L213)
explain why the function's result sort matters. The word `def` in
`#help command def` also produced an erroneous incomplete declaration.
Independent probes found reversed data and proof positions in named and explicit
Fin constructors, and missed proof arguments in optional indices, local records,
and checked getters. These are ordinary Lean programs verified with 4.38.0-rc2.

**Market check** The [VS Code manual](https://github.com/leanprover/vscode-lean4/blob/master/vscode-lean4/manual/manual.md)
(blob `0ce95e17`) places diagnostics at the edit location.
[lean-fmt](https://github.com/jcreinhold/lean-fmt) (README blob `27092c76`)
previews diffs and recognizes changed inputs.
[lean-metrics](https://github.com/AxiomMath/lean-metrics) (README blob
`6ffdc5a2`) provides structured project metrics on built code. The useful
combination here is a repair at the finding, followed by a project-wide assessment
with the same proof exclusions and an explicit account of scope changes.
Automatic rewrites and a new editor extension lacked operating evidence.

**Decision** Proceed with v1.1. Retain previous files in tab memory, reuse the
comparison engine, distinguish absent files from repairs, improve the list
guidance and correct the observed proof and command boundaries. Test both
directions, including cases where the data field really is unfinished.

## 2 · Seeing the edit and keeping the repair · 2026-12-23

**Installed version** 1.1.0, `c839489`. The Anvil feedback queue was empty.
Additional touch tests exercised 320 and 390 CSS pixel widths with a one-line
definition and a second example with a multibyte character before `items.head!`.
All four selections were correct. All four were invisible. The textarea's
horizontal offset stayed at zero for 464–471 pixels of text inside a 252–322
pixel field. Typing still replaced the unseen expression.

A repaired caption function gained three points. The export menu offered JSON,
interactive HTML and print. Neither report contained the repaired literal and a
reload correctly cleared local state. This is desirable for report privacy, but
the user still needed to recover a copy of the fixed program. A deliberate,
separate working-copy download addresses that need without changing report
privacy or writing to the original files.

**Market and research** [Lean Web](https://github.com/leanprover-community/lean4web/blob/65748d8228a752e9773e5724c298d0efd81ee39d/client/src/utils/SaveToFile.tsx)
supports single-file and project downloads. [CodeMirror](https://github.com/codemirror/view/blob/main/src/editorview.ts#L890-L914)
(blob `63cbfaad`) distinguishes vertical and horizontal range visibility. Both
address the issues observed here. Collaboration services, hosted elaboration
and automatic storage failed the evidence test.

The [additional compiler study](evidence/v1.1-extended.json) checked 808
declaration positions in ten further files, including arrays, vectors, dates,
network addresses and optional values. Of 696 programs and 112 proofs, four
programs were incorrectly excluded. The [array implementation](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Init/Data/Array/Basic.lean#L295-L296)
demonstrates why a predicate argument to GetElem does not make the instance a
proof. A second paired program confirmed that an inequality in an if-condition
could also hide a data hole. Lean identified both unfinished values at lines
11 and 14. The source engine reported neither.

**Decision** Build v1.2 with visible selections, an explicit way to save working
copies, and better recognition of data types containing predicates. Keep the
source and report actions visibly separate. Repeat the additional study and the
earlier suite. This is regression evidence, without a population accuracy claim.

## 3 · Beginner programs with explicit types · 2026-12-23

**Installed version** 1.2.0 at `36a6965`. The source scan of [Functional
Programming in Lean](https://github.com/leanprover/fp-lean/tree/b777f3371d8b4323e892403314a0bf34d8059fad)
covered 145 files, 65 with programs, 1,971 program units and 356 excluded
declarations. Only one of 1,514 findings concerned correctness. This distribution
alone says little about defects. To assess a specific failure, we also tested a
small booking program with annotations, documentation and an excluded theorem.

| Case | Source score | Trusted score | Lean errors |
| --- | ---: | ---: | ---: |
| Original booking program | 100 | 69 | 5 |
| Repaired values | 100 | 100 | 0 |

The source scan missed a Boolean used as a count, a Boolean used as a message,
a string used as a flag, a string used as a character and a number used as a
Boolean. A string used as an `Option String` worked. In a second exercise,
19 explicit types paired with 11 representative values yielded 145 compiler
errors across 141 rejected declarations and no source correctness finding. Four
negative numerals each lacked two instances. The other 68 declarations compiled. The initial run hit Lean's
100-error limit. A repeat with a higher limit covered the final declaration.

**External check.** Revisited the [textbook](https://github.com/leanprover/fp-lean)
and [lean-fmt](https://github.com/jcreinhold/lean-fmt) (README blobs
`b9f98681` and `27092c76`). Reviewing incomplete programs without a successful
build serves both editing and learning. Lean's [expected type handling](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/App.lean)
and the [manual on coercions](https://lean-lang.org/doc/reference/latest/Coercions/)
explain why string matching alone overstates the evidence. Numerals use
type classes. A real Lean check accepted local `OfNat` and `Coe` instances,
a local type alias and a binder named `true`. Anvil returned no feedback.

**Decision.** Add one medium-confidence warning for clear conflicts under
standard instances. Check explicit declarations, preserve evidence boundaries,
suppress known overrides and avoid duplicating trusted diagnostics. General
inference, evaluating user syntax and a course authoring system lack supporting
evidence or would compromise the default execution boundary.

## 4 · Targeted reviews in a repository · 2026-12-23

**Installed version** 1.3.0, `96780b5`. Three clean offline installations
under CPython 3.11.18, 3.12.14 and 3.13.5 passed doctor with no Lean or Lake
on PATH. Each of the five example reports was identical across all three
interpreters, byte for byte.

Four successive versions of a new three-file Parcel project built with Lake.
Source and trusted Lake reviews used the same custom weights and a grouping
threshold of four. Each assessment excluded two theorems. The regressed
version had warnings about unchecked list access and an unsafe cast, with
additional observations in each of the other four dimensions.

| Project state | Source and trusted scores | Findings | Gate at warning |
| --- | ---: | ---: | --- |
| Initial version | 100 | 0 | Passed |
| Regression | 87 | 10 new | Failed |
| Proof reflow | 87 | 10 retained | Passed |
| Repair | 100 | 10 resolved | Passed |

**Targeted review.** All ten repository-wide SARIF paths resolved against the
checkout. Repeating the default scan on `Parcel` or just `Parcel/Queue.lean`
produced `Queue.lean`. Without the custom policy, none of nine reported
locations could be opened from the checkout root in either run. Under the
same custom policy as the full assessment, comparing the identical single
file to the full report returned ten new, zero retained and ten out of scope.
The gate failed with three new warnings. That is friction for review of a
change that touches a small part of a repository.

**External check.** The current [SonarQube overview](https://github.com/SonarSource/sonarqube)
and [Lake documentation](https://github.com/leanprover/lean4/tree/master/src/lake)
highlight quality gates and integration with project commands (README blobs
`768eedad2` and `2bc9c7832`). The [SARIF SDK](https://github.com/microsoft/sarif-sdk)
and [GitHub code scanning guidance](https://github.com/github/docs/blob/main/content/code-security/reference/code-scanning/sarif-files/sarif-support.md)
cover interchange and alert continuity (blobs `cfed05c18` and `4955da703`).
GitHub specifically requires consistent file paths across reports. The local
test measures resolution and comparison. It does not claim successful upload
to any external service.

**Decision.** Give the CLI an explicit repository anchor while preserving the
portable common-root default. Keep input selection separate. Support exclusions,
local imports, trusted runs and comparisons against an earlier full report.
Anvil returned no open feedback. Operating evidence supports the local path
fix. There was no evidence for a hosted scanning service or automatic uploads.

## Round 5 · Can a large proof edit move programming scores?

**New operating evidence.** Used the installed v1.4.0 command at `e848077`.
A generated timetable contained twelve namespaces, 132 program declarations,
36 standalone proof declarations and 72 embedded proofs. It used a record
with a dependent field, Fin, Option, Subtype, an explicit constructor,
a local hypothesis and a tactic producing data. Lean rejected the first
fixture's layout inside a record. Parenthesizing the field proof in every
variant corrected the fixture before measurement. Lean then accepted all
four snapshots, with expected warnings for placeholders and the use of
`def` for a proposition.

| Change | Result in each of source and trusted mode |
| --- | --- |
| Initial review | 194 observations spanning all six dimensions, score 93 |
| Replace each of 108 proofs with a multiline placeholder | Same 194 fingerprints and six scores, zero new or resolved. No marker text in any of the five exports |
| Also replace the value of each dock index with `sorry` | 12 new COR001 errors on the 12 expected lines, gate exit 1, score 69 |
| Restore the 12 values alone | 12 resolved, score 93 and gate exit 0 with every proof still unfinished |

[Eight report summaries](evidence/v1.4-proof-edits.json) include the digest
of ordered declaration names, rules and fingerprints. Each JSON and SARIF pair
passed schema validation. These repeated shapes exercise consistency under
many edits. They are a controlled test, not 108 independent grammar forms.

**Market and research.** Checked [Lean for VS Code](https://github.com/leanprover/vscode-lean4)
(blob `56e9b1ad4`), [Jixia](https://github.com/frenzymath/jixia)
(`d070f2cf5`) and [lean-metrics](https://github.com/AxiomMath/lean-metrics)
(`6ffdc5a21`). The IDE, declaration and tactic extraction, and project
dependency metrics serve different review tasks. Lean's current
[info tree](https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/InfoTree/Types.lean)
(`764867588`) and the pinned release's
[declaration metadata](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Term/TermElabM.lean#L1659)
provide syntax positions and type context. The trusted path already uses
these distinctions without scoring the user's proof strategy.

**Decision.** No issue was reproduced in comparison, repair guidance or
scope for the measured cases. Adding proof statistics would distract from
the programming assessment. This run provided no need for an IDE service
or a new compiler dependency. Anvil had no open feedback. No idea passed
the evidence test. Empty round 1.

## Round 6 · Can a reviewer act on a large assessment?

**New operating evidence.** Two fresh installed workbench runs at 1,366
and 320 pixels selected 100 files including 20 proof-only files, rejected
a 101-file replacement and kept the full selection. Editing the last file
cleared one of 80 partial-access warnings. Each run exported 100 matching
ZIP members, three matching JSON results and a disconnected HTML view with
no requests. The five requests made during each live journey were loopback
only. The original files stayed byte-identical.

**Decision gap.** Seeing “Good” beside a correctness score of 52 prompted
a second test. A correctness floor of 80 correctly failed and returned 1
but the HTML still displayed “Good”. A 36-unit program introduced a single
new partial-access warning. The score rounded to 100 in both versions.
The CLI returned 1 and the report listed the reason, yet the headline read
“Strong” above a green “Score unchanged” comparison. A review decision can
be lost in that presentation. Keep the documented arithmetic and give the
gate and the actual severity precedence over subjective grades.

**Input and accessibility.** The [Lean Web](https://github.com/leanprover-community/lean4web)
and [CodeMirror](https://github.com/codemirror/dev) projects (blobs `6faaab19f`
and `06ad2e48d`) provide useful comparisons for a browser editor. MDN's
[file selection guide](https://github.com/mdn/content/blob/main/files/en-us/web/api/file_api/using_files_from_web_applications/index.md)
(`61c06ef0e`) and the [OWASP file upload guidance](https://github.com/OWASP/CheatSheetSeries/blob/master/cheatsheets/File_Upload_Cheat_Sheet.md)
(`b1fbc8d5f`) supported exercising count, labels and limits. No batch failure
was reproduced that warrants adding external storage or changing the limits.

The [W3C guidance](https://github.com/w3c/wcag/blob/main/understanding/21/label-in-name.html)
and [axe rule](https://github.com/dequelabs/axe-core/blob/develop/lib/rules/label-content-name-mismatch.json)
(blobs `0e0ff954a` and `815df84c9`) informed a separate check. axe-core
4.14.1 flagged six controls on each of the overview, files and scope views
at both widths. Chromium's accessible name contained “Correctness 99”.
The DOM concatenated that visible label as “Correctness99”. Separating
the words in a test copy removed all six alerts while preserving the
accessible name. This is a reproducible discrepancy in the text
representations. No screen reader failure was assumed.

**Decision.** The [SonarQube quality gate](https://github.com/SonarSource/sonarqube)
(`768eedad2`) is relevant to this demonstrated conflict. Present failed
gates with the score, keep reasons visible, make additions stand out
when rounding hides them and keep all six control labels consistent in
the document and accessibility tree. Anvil had no open feedback. Open v1.5
and reset the empty count.

## Round 7 · What changes in a real library update?

**New operating evidence.** Six pinned public source snapshots from four
projects contributed 1,752 file assessments in the installed v1.5.0
command. No code from those libraries was executed. A second run reversed
the file argument order and changed the Python hash seed. All 30 files
matched byte for byte. Every JSON and SARIF document validated. All
11,648 SARIF results matched the original labels, lines and Unicode
column ranges. [Revision metadata, observations and hashes](evidence/v1.5-library-revisions.json)
are available for comparison.

| Source | Files | Comparison |
| --- | ---: | --- |
| [Lean CLI](https://github.com/leanprover/lean4-cli) | 5 | Independent review of a command DSL |
| [ProofWidgets](https://github.com/leanprover-community/ProofWidgets4) | 49 | Independent review of a UI library |
| [Quote4](https://github.com/leanprover-community/quote4) | 28 then 28 | 257 retained, two new observations on the added test definition. The score stayed level |
| [Verso](https://github.com/leanprover/verso) | 800 then 842 | 5,137 retained, 276 new and 24 resolved. All 773 unchanged files had stable identities. The 42 added files correctly suppressed the score delta |

**Where a reviewer would lose confidence.** Verso contained three error
observations in each revision. Two were intentional unfinished definitions.
The third was a parenthesis in
[HTML prose](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/verso-manual/VersoManual/Bibliography.lean#L291).
A five-program reproduction compiled with `Lean.Data.Html`. Each engine
reported six findings. Only the unfinished value in an interpolation
belonged to the program. A second compiler-accepted fixture declared a custom
braced term with a literal opening parenthesis. Its syntax quotation absorbed
the next definition and theorem in source projection. In a separate consumer
both engines reported a delimiter error for the accepted custom notation.

**External check.** Reviewed [lean-fmt](https://github.com/jcreinhold/lean-fmt)
(`27092c763`), [lean-cyclo](https://github.com/alok/lean-cyclo)
(`e424cc6e3`), the [Lean linter](https://github.com/leanprover/lean4/blob/master/src/Lean/Linter/Basic.lean)
(`ca1e8ac7e`) and [Ruff](https://github.com/astral-sh/ruff) (`64535d2ea`).
Program syntax is central to useful formatting, complexity and diagnostic
reports. The pinned [Lean HTML parser](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Data/Html/Syntax.lean)
distinguishes text, comments, tag attributes and interpolated Lean terms.
The [upstream tests](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/elab/html_syntax.lean)
include code inside attributes and markup that looks like ordinary Lean.

**Decision.** Handle built-in HTML explicitly. Preserve Lean in brace
interpolations, avoid exposing prose in excerpts, and keep malformed input
visible. Recover the end of custom syntax quotations. Rely on compiler
evidence for recognized, accepted declarations with unusual delimiters.
Arbitrary custom grammar remains a source-mode limitation. Anvil had no
open feedback. Open v1.6 and reset the count.

## Round 8 · Library source directories

**New operating evidence.** The [layout study](evidence/v1.6-layout.json)
used installed v1.6.0 in four fresh, dependency-free Lake projects. Each
had two `lean_lib` targets under `packages/domain` and `apps/mobile/logic`.
All twelve modules built successfully. The same input files went through
the source and trusted Lake CLI, with JSON baselines and a gate on errors.

| Revision | Source result | Trusted result |
| --- | --- | --- |
| Clean | 100, six units, one proof | 100, five units, two proofs |
| Change only evidence of an imported predicate to `sorry` | 69, gate failed | 100, gate passed |
| Also omit a String value | Two unfinished values | One unfinished value |
| Restore the String and reflow the proof | 69, gate failed | 100, gate passed |

Both modes reported zero of the three local imports. The compiler knew
the imported predicate from Lake. The source engine looked for
`TransitTypes/Registry.lean` at the reported root, under `src` or under
`lib`. The real label starts with `packages/domain/`.

**Independent reference.** Reviewed the 30 distinct literal `srcDir`
values in the pinned [Verso package](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/lakefile.lean).
Resolved its reported import names by joining each to each selected root,
requiring a unique existing source and limiting the graph to files with
program units. This gave 1,134 and 1,227 distinct direct edges on the two
revisions. There were no quoted import names or alias collisions in this
reference. No build script was executed. Computed paths require a separate
check. These counts use the v1.6 unit classifications.

**External check.** [Lake](https://github.com/leanprover/lean4/blob/master/src/lake/Lake/Config/LeanLib.lean)
combines package and library source directories (blob `5396f3d21`).
[importGraph](https://github.com/leanprover-community/import-graph)
(`7d4796edf`) and [lean-metrics](https://github.com/AxiomMath/lean-metrics)
(`6ffdc5a21`) emphasize real project dependencies.
[Ruff](https://github.com/astral-sh/ruff/blob/main/docs/faq.md) (`5f2905105`)
documents configuring source directories and the limits of guessing from a
filename. Anvil had no open feedback.

**Decision.** Accept project-relative source directory mappings for the
CLI and explicit TOML. Keep report paths and selected files unchanged.
Use the same mapping for predicate exports and graph edges. Show possible
directories for unresolved imports without using speculative matches for
classification. Avoid loading package configuration automatically or
running project code. Reset the count and open v1.7.

## Round 9 · Coursework with mixed program and proof exercises

**New operating evidence.** The [course exercise](evidence/v1.7-classroom.json)
installed the wheel in a new Python environment with Lean and Lake absent from
PATH. A Unicode path, explicit course rubric and all six score floors worked
without a build. All five exports passed their checks on each of five revisions.
A draft scored 69 with 14 findings in six dimensions. Editing only a theorem
kept all identities. Repairing the program scored 100 and resolved 14. A new
program hole then failed the gate. Its repair restored 100.

Next, the [17-file lab](evidence/v1.7-lab.json) used every Lean file from
the [University of Cagliari programming languages lab](https://github.com/informatica-unica/pl-lean/tree/93b653419861de53fff995df8f14d847e7b787ce/PL_Lean).
Verified the Git blob IDs and read the files as data. In the teaching material
`sorry` can fill either a program or a proof exercise. Reviewed the types of
23 examples that v1.7 treated as program units. Their signatures use local
`let` bindings, Boolean values as propositions and course-specific notation.
Three program errors landed within these examples. Changing only a typing
derivation at line 448 of `PL11_TypedArith.lean` resolved one error. Reverting
the edit failed the regression gate. Replacing all 23 proof bodies in a copy
introduced 13 observations and resolved two, moving the score from 69 to 68.

**Market and research.** The [GitHub Classroom command grader](https://github.com/github-education-resources/autograding-command-grader)
uses command exit status to award points. The [Lean Quiz Template](https://github.com/Seasawher/lean-quiz-template)
checks theorem submissions. [cLEANsheet](https://github.com/ANRGUSC/cLEANsheet)
distinguishes static results from verified builds. The course's own directions
and [Functional Programming in Lean](https://github.com/leanprover/fp-lean)
give context for reviewing data and proofs side by side. Lean defines
[Boolean coercions](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Coe.lean#L306-L311)
and [expands infix declarations](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Mixfix.lean#L18-L31)
as notation. The source scanner must infer only the cases supported by visible
evidence. A broad rule that treats every `by` as proof would hide valid data
exercises. Anvil's feedback queue was empty.

**Decision.** Accept the signature and notation changes for v1.8 and reset
the count. Require compiler comparisons on original typed controls, including
data forms with visually similar syntax. Keep the course sources out of the
distribution. No assignment was submitted or graded for an actual student.

# Verification record

The [specification](../SPEC.md) defines the acceptance conditions. The
[development guide](../CONTRIBUTING.md) lists the reproducible commands.
This record distinguishes release-time measurements from universal guarantees.
[Continue to v1.8 and later](verification-continued.md).

## v1.0 source review

The [corpus run](evidence/v1.0-corpus.json) processed each regular UTF-8 file
independently, using the default policy. Results describe source classification,
including test fixtures and deliberate negative examples. Finding counts have
no interpretation as defect rates.

| Tree | Files processed | Program units | Excluded proof declarations | Embedded exclusions | Ambiguous exclusions |
| --- | ---: | ---: | ---: | ---: | ---: |
| CSLib | 401 | 2,399 | 4,633 | 298 | 280 |
| Reference manual | 158 | 602 | 1 | 5 | 0 |
| Lean | 8,687 | 100,215 | 93,532 | 4,626 | 2,783 |

Of 9,252 Lean paths, 9,246 were processed, three symlinks were skipped,
and three invalid UTF-8 negative fixtures were explicitly recorded. The manual
contained 123 unclassified or documentation starts. Verso text and embedded
examples after a document command are outside scope.

A separate whole-project run of CSLib found 447 direct local import edges and
no detected cycles among program modules. It excluded 4,639 proof declarations
and retained 2,393 units. The six additional exclusions illustrate why supplying
related files together improves recognition of imported predicate types.

Both engines covered all 19 multiline proof ranges in Lean's two upstream
folding fixtures. A [separate comparison](evidence/v1.0-compiler.json) checked
598 declaration positions in seven standard-library files. Lean identified
425 proofs and 173 program declarations. The release source classifier matched
all 598 positions. An earlier trial missed both LawfulSingleton instances,
which motivated the pinned predicate-name index. This is a regression sample
used during development. It is neither a blind accuracy estimate nor a check
of every possible nested proof.

```sh
python3 -m tools.corpus /path/to/cslib /path/to/reference-manual /path/to/lean4 \
  --trusted-reference /path/to/lean4
python3 -m tools.semantic_oracle --trusted-reference /path/to/lean4
```

Use only trusted, matching official sources for `--trusted-reference`.
See [source provenance](sources.md) for the revisions and transfer limitation.

## Coverage and review

| Requirement | Primary evidence |
| --- | --- |
| REQ-001, REQ-004, REQ-005 | Installed report journey, rule catalog, report and SARIF schema validation |
| REQ-002, REQ-003 | Paired proof edits, Lean type mismatches, mixed goals, direct imports and standard-library classification |
| REQ-006, REQ-007 | New, retained and resolved fingerprints, absolute score gates and CLI exits |
| REQ-008 | Real symlink paths, inert Markdown and HTML, no execution by default, bounded I/O and loopback request checks |
| REQ-009 | Headless Chromium journeys, mobile viewport, same-origin requests, disconnected HTML and exports |
| REQ-010 | Offline wheel installation and isolated CLI and Lake runs |
| REQ-011 | Local groups, shadowing and cyclic module examples |
| REQ-012 | Merge-gate tests, actionlint and read-only GitHub rejection of an already merged PR |

The independent code review reproduced six initial failure groups. Regression
tests cover data-producing tactics, default arguments, source aliases, logical
line counts, diagnostics and proposition shapes. Additional probes found
expected-type and unsolved-goal issues. The bridge now checks the required
type and filters goals while Lean still retains their type information.
The independent security follow-up verified the original application issues
after changes to path traversal, Markdown rendering, resource bounds and
baseline validation. Baseline authenticity depends on storage controlled by
the reviewer. Local policy checks cannot establish live remote enforcement.

The current release status, dated evidence and external blockers are in
[GOAL.md](../GOAL.md). No remote build, paid review, market-share study or
production user adoption is implied.

## v1.1 repair and comparison study

The [first operating review](rounds.md) led to three further requirements.
The [repeat corpus run](evidence/v1.1-corpus.json) again processed 9,246 files
and covered all 19 upstream multiline ranges in both modes. More predicate
parameters are recognized. On the Lean tree the source classifier now excludes
93,728 proof declarations and retains 100,019 program units. Classification
counts are descriptive. The [compiler sample](evidence/v1.1-compiler.json)
matched 425 proof and 173 program positions with zero compiler or metadata errors.

| Requirement | Evidence |
| --- | --- |
| REQ-013 | Chromium exercised multi-file edits, precise location selection, cancellation, filtering, repeated comparisons, mobile, full JSON equality and disconnected HTML |
| REQ-014 | Comparing the unchanged file set recovered +3, one retained and one resolved. Omitting Queue.lean produced one out of scope, one resolved, and no score delta. A Markdown renderer checked literal path handling |
| REQ-015 | Independent CLI recheck at `ecce4b2` ran 36 inputs in both modes. All nine data holes had the expected lines and columns, 15 invariant pairs kept their scores, fingerprints and declaration metrics, and five changed-data pairs failed the intended gates |

Run `python3 -m tools.acceptance scope` and
`python3 -m tools.acceptance arguments` with the installed command. The second
journey elaborates the included trusted fixtures. To run the automated browser
checks, use `python3 -m unittest tools.browser_test -v` with the pinned dev tools.

Three adjacent cases from the independent review exposed mistaken positions
for named type arguments on checked getters and for a value returned inside an
Option computation. The extended `tests/test_arguments.py` checks the data and
proof positions with the source engine and Lean. The installed resource check
uses the same script inventory as the browser page builder.

## v1.2 visible edits, downloads and program types

The [second operating review](rounds.md) supplied three further requirements.

| Requirement | Evidence |
| --- | --- |
| REQ-016 | Four earlier offscreen selections became visible with the correct replacement range. The 320 and 390 pixel touch tests recorded horizontal offsets 219 and 149 for ASCII and 212 and 142 for Unicode. Two longer examples also scrolled vertically |
| REQ-017 | The installed working-copy downloads reproduced the exact submitted single file and both ZIP entries, including proofs. The original files were unchanged. Both report formats omitted six private test markers. Tests cover aliases, unsafe components, reserved devices, flat member names and file modes |
| REQ-018 | The [extended comparison](evidence/v1.2-compiler.json) matched all 869 program and 537 proof declarations at the tested positions. It included the four GetElem misses from v1.1. Separate cases cover an unfinished data branch, a proof conditional, a match returning a proposition and a shared Fin constructor in both arms |

```sh
python3 -m tools.semantic_oracle --trusted-reference /path/to/lean4 --extended
python3 -m tools.acceptance conditional
```

Both commands elaborate trusted programs. These tests check declaration positions
plus selected argument cases. At `b30a797` the independent replay of thirteen
examples yielded 26 CLI reports. Both engines identified all fifteen data holes
and excluded twenty-two proof placeholders. These figures describe selected
regression examples. They cannot establish the accuracy of a full parser or
the correctness of Lean proofs.

The [repeat source scan](evidence/v1.2-corpus.json) covered 9,246 readable
files. On Lean itself it retained 100,030 units and excluded 93,717 proof
declarations. Both engines covered all 19 upstream proof-folding ranges.

## v1.3 explicit primitive types and projection

[Round 3](rounds.md) led to REQ-019. On the booking program, source review
identified lines 2, 5, 8, 11 and 17 and the score moved from 100 to 88.
Trusted mode produced five COR006 errors on the same lines, a score of 69
and no redundant source warning. Fixing the five values produced 100 in both
modes. Both accepted the implicit conversion to `Option String`. The excluded
theorem did not contribute to either score.

| Scope | Measurement |
| --- | --- |
| [Direct values](evidence/v1.3-literals.json) | 209 declarations across 19 independent batches. Lean reported 145 errors on 141 lines. Source review warned on those exact lines, once each, and left the other 68 clear |
| [Library declarations](evidence/v1.3-compiler.json) | 869 program and 537 proof positions. No disagreements, compiler errors or missing metadata in this sample |
| [Source corpus](evidence/v1.3-corpus.json) | 9,246 readable files in the original three trees, plus 145 files in the additional textbook tree. Both modes covered the 19 multiline proof ranges in the upstream fixtures |

The numerical comparison runs 11 fixed values against each type. It checks
the default prelude. Application-specific instances, arbitrary expressions,
macros and whole-program correctness are outside that study.

```sh
python3 -m tools.literal_study
python3 -m tools.acceptance literals
```

### Inspecting the differences

The two new COR010 observations in the source corpus were intentional
negative tests. One is an [expected missing instance](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/elab/1163.lean#L23)
and the other is a [string in a natural-number declaration](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/lake/tests/leanExit/TypeError.lean#L1).
The first trial also flagged lines 8 and 11 of the [hover fixture](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/server_interactive/hoverTacticHoleSibling.lean#L8-L14).
Projection had erased data tactics inside the parentheses. After the fix,
all three examples retained their data and the file produced no findings.

Two additional execution observations arose in
[10488](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/elab_fail/10488.lean#L6)
and [scientific](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/elab_fail/scientific.lean#L10).
The earlier scanner parsed a trailing decimal point as punctuation connecting
the next command. A regression test now distinguishes all four adjacent
`#eval` commands without running them. They identify execution boundaries.
A reviewer must decide whether the behavior is appropriate.

The textbook run retained 1,971 programs and excluded 356 proofs with the same
1,514 observations by rule and location. One fewer uncertain region was
recorded in `DependentTypes/DB.lean` when a tactic producing a natural number
was recognized as data. That affected five fingerprints on repeated evaluation
commands. Compare releases with care when tokenization or classification changes.

### Independent checks

At `df493d2` a reviewer used the installed browser app at 320 and 1,260 pixels.
The exact Unicode literal stayed selected after a proof reflow. Replacing it
raised the score from 97 to 100 and resolved the warning. Seven JSON exports
agreed with the CLI. Three disconnected HTML sessions made no requests.

At `d700bed` a second reviewer replayed 33 inputs through both modes with
separate Lean compilations. All 17 unfinished values were identified, including
eight previously hidden by grouping. Trusted diagnostics matched 67 compiler
error positions. The two proof-only pairs kept identical scores and findings
in each mode. The cases included deliberately malformed programs and unresolved
generic types. Source review does not predict every compiler error.

A separate review identified exposure of numeric and Boolean tokens in
excerpts. After the repair, 77 excerpts in each of the JSON and HTML outputs
masked these values, including 58 other observations on the same lines.
Turning COR010 off left those 58 masked. A ten-case check preserved all 21
earlier ordered fingerprints. In a larger exercise, seven of the earlier 71
fingerprints changed when octal and scientific forms became single tokens.
Use the same engine version for regression gates. Identifiers, file paths and compiler messages
can still disclose sensitive information.

## v1.4 project paths and comparisons

[Round 4](rounds.md) led to REQ-020. The [project study](evidence/v1.4-project.json)
used a real three-file Lake application in four states. Installed revision
`f6a9910` ran from a checkout root with a common policy and the relevant
source or trusted baseline. It selected a directory or one file in that
directory, keeping the same project root.

| Observation | Source and trusted Lake results |
| --- | --- |
| Unchanged queue under a full-project baseline | Ten retained, zero new or resolved, no score delta. A warning gate passed |
| Proof reflow | All ten identities retained after the locations moved |
| Repaired queue | All ten observations resolved in the selected scope |
| New regression against the clean queue | Ten added, including three warnings. Both warning gates exited 1 |
| Exports | 18 bundles, 90 report files, 100 matching SARIF locations and identities. JSON and SARIF each passed their schema. None included the checkout's absolute path |
| Offline interpreters | Python 3.11.18, 3.12.14 and 3.13.5 without Lean on PATH. All ten files from the two example bundles matched byte for byte |

Seven independently written modules compiled with Lean 4.38.0-rc2. Before
the fix, quoted identifiers hid three direct imports. Afterward, six of six
project edges and five of five subset edges resolved in both modes. A separate
compiled example imported `«A.B»` and `A.B` together. They resolved to the two
different files. See the [compiler comparison](evidence/v1.4-compiler.json)
for a separate check of 1,406 library declaration positions.

```sh
python3 -m tools.acceptance repository
python3 -m unittest tests.test_project_root tests.test_imports tests.test_safety
```

An independent 390-pixel touch session at `8df1a23` selected exactly
`stops.head!` in `Étape #2.lean`. Replacing it raised the score from 97 to
100 and resolved one observation. A disconnected Chromium page loaded the
unmodified HTML contents, made no requests and exported the same JSON as the
CLI. Browser policy blocked a direct file URL in that test environment.

Independent replay at `f6a9910` ran 41 CLI commands on 20 fixture files.
Both engines retained all ten observations on each unchanged subset and
reported the two genuine additions on the changed queue. All 196 SARIF
locations across 25 bundles resolved. Pandoc CommonMark and markdown-it
preserved the ampersand in `Shipping & Returns/Queue.lean`. A second check
with ten rendered finding locations and two scope lines found no active
links or images. Seventeen invalid selections failed with no output.

One additional case passed an empty string to `--project-root`, as could
happen with an unset shell variable. The CLI accepted it as the current
directory. At `a10f4cc` it rejects that input before writing any files.
A literal `.` still selects the current directory.

The [new source corpus run](evidence/v1.4-corpus.json) matched the v1.3
per-rule counts, scope totals, skips and proof-range results on 9,246
readable files in the three original trees and 145 extra textbook files.
The single-file corpus cannot exercise cross-module imports. The separate
compiled module fixtures above test that boundary.

## v1.5 decisions and keyboard controls

[Round 6](rounds.md) led to REQ-021 and REQ-022. The installed build at
`b44cb01` produced the [recorded outcomes](evidence/v1.5-decisions.json).

| Review | Overall | Outcome beside the score |
| --- | ---: | --- |
| 80 partial accesses, correctness 52 below a floor of 80 | 86 | Gate failed |
| One warning at a warning gate in 36 units | 100 | Gate failed |
| Only proofs with a positive minimum | N/A | Gate failed |
| One documented, clean definition | 100 | No findings |
| One unfinished value with no gate | 69 | 1 error |
| One undocumented declaration with no gate | 99 | 1 info item |

Independent review at `3084f9a` compared 47 cases per version between 1.4 and
1.5. The 35 source cases and 12 trusted cases yielded 29 passes and 18
expected gate failures each. All scores, exit decisions, 79 finding instances
including fingerprints and 22 comparisons agreed. JSON differed only in
version and reason wording. The 27 reasons matched stderr, text, Markdown,
JSON and HTML. SARIF preserves findings and their comparison state. Use the
process exit code or JSON for the gate decision.

At 320 and 1,366 pixels, all 94 disconnected views of the 47 v1.5 exports
showed the expected counts and decisions. No page errors or requests were
observed. These tests supplied the exported HTML directly to Chromium.

**Input and filters.** At each width, the installed workbench kept all 100
files after a rejected 101-file replacement. A correction to the final file
retained 79 warnings and resolved one with the overall score unchanged.
All 100 ZIP members matched the submitted text. Original, revised and
offline JSON matched the CLI results. The only live requests were to the
local page, two assessments, the working ZIP and the HTML export.

An independent review found that pressing a score button reset the other
filters. After the fix at `b44cb01`, Enter, Space and touch retained the
selected warning and file. Clearing the file filter alone kept the search,
severity, change status and dimension. Tests exercised 320 and 1,280 pixels.

**Accessibility.** axe-core 4.14.1 examined seven views at 320 and 1,366
pixels. No automated violations remained. The tool marked dial contrast
and pagination symbols for more review. Against the navy panel, the measured
ratios for the number and caption were 14.03 and 9.05 to 1. The amber status
measured 10.49 to 1. The arrow controls exposed “Next page” and “Previous
page” and moved from rows 1–12 to 13–24 and back by keyboard. These tests
are a limited check of this browser, not a conformance certification.

```sh
python3 -m tools.acceptance decisions
python3 -m unittest tests.test_decisions tools.browser_test -v
```

## v1.6 markup and local grammar

[Round 7](rounds.md) led to REQ-023 and REQ-024. The installed candidate
at `ecb63cb` used 39 files that matched the working source. The first card
compiled with five program definitions, one theorem and one unfinished
program value. The two v1.5 reports each had six findings. Both engines
now find only the actual data hole on line 15. A second example retained
all eight data locations and two genuine notes about line length and
disconnected code. Tests cover comments, raw attributes, tag names, nested
content, spread, Unicode and data-producing tactics.

### Evidence from the source collections

The [corpus](evidence/v1.6-corpus.json) retained 103,099 units and excluded
98,351 proof declarations in the 9,246 readable files in the three principal
trees. Both modes covered all 19 reference proof ranges. The separate
[typed comparison](evidence/v1.6-compiler.json) matched 869 programs and
537 proofs with zero disagreement and no missing metadata.

A paired v1.5 versus v1.6 source pass over 6,059 files with potential
quotations, syntax or markup in the four collections retained all 69,552
excluded declarations in that subset. Only six files changed in unit counts,
line counts or rule locations.

- `tests/elab/html_syntax.lean` gained 58 evaluation commands and one macro.
  The resulting 93 `#eval` lines match the file, including a guarded command.
  It lost two delimiter errors, 20 spacing notes and one long declaration.
- `tests/elab/html_cmd.lean` gained all seven `#html` commands. Each is an
  execution notice. Source review ran none of these commands.
- In the negative parsing fixture, the incomplete attribute at line 17 is
  reported as one unclosed literal in place of two separate delimiter errors.
  An unterminated literal can still absorb following lines.
- Three files in *Functional Programming in Lean* lost 13 counted lines
  of literal markup. Their units and findings were unchanged.

See the original [v1.5 study](evidence/v1.5-library-revisions.json) and
the [v1.6 replay](evidence/v1.6-library-revisions.json). These are external
sources read as text only. Reversing the file arguments and changing the hash
seed reproduced each of 30 exports byte for byte. All 11,613 SARIF results
matched the corresponding JSON findings and actual source coordinates.

| Source | Units | Findings | Difference from v1.5 |
| --- | ---: | ---: | --- |
| Lean CLI | 305 | 193 | Unchanged |
| Quote4, earlier | 271 | 257 | Unchanged |
| Quote4, later | 272 | 259 | Unchanged |
| ProofWidgets | 384 | 406 | 27 additional `#html` commands, 15 real spacing observations and one removed colon observation in prose |
| Verso, earlier | 8,260 | 5,123 | Removed 38 findings |
| Verso, later | 9,449 | 5,375 | Removed 38 findings |

Each Verso revision lost the false parenthesis error, 25 line-width notes,
six spacing notes and six length observations. No definitions were lost.
Both intentional unfinished program values remained. Across the revision,
5,099 findings were retained, 276 new and 24 resolved. The 42 added files
suppressed the score delta. All 773 unchanged files kept stable identities.
The repository-level scan reported zero local module edges across Verso's
multiple library roots. This needs a separate project-layout check.

[ProofWidgets](https://github.com/leanprover-community/ProofWidgets4/blob/1e899575261fdacba2dfae571817964af264aee9/ProofWidgets/Data/Html/Elab.lean#L127-L151)
uses Lean's HTML parser for `jsx%`. Its component fields can carry arbitrary
types. Source review keeps ambiguous tactics there uncertain. The JSX
excerpts masked text and retained interpolated expressions.

### Independent controls

A first code review exposed missing data tactics, raw strings, an attribute
starting with a right brace, a modulo expression and punctuation that
absorbed the next theorem. The privacy recheck at `9f90eae` covered 60
exports, with no sample marker exposed. The later code review at `ecb63cb`
replayed 29 controls in both modes, 25 accepted by Lean. Source review
cleared exactly the nine remaining false delimiter errors. Lean rejected
eight additional malformed uses and all eight received COR005. All twelve
proof-only comparisons preserved findings and scores.

The [generated grammar batch](evidence/v1.6-grammar.json) combines seven
punctuation tokens with four atomic argument categories. Both modes kept
85 units and excluded 28 theorems. Replacing every proof with `by sorry`
kept the same 100 and the same single cohesion note. The larger 108-proof
study also preserved all 194 findings. Both modes detected the twelve
data changes and their repairs.

Two independent browser runs at 320 and 1,280 pixels selected the exact
Lean expressions inside markup. Six working copies matched their expected
text. Six offline HTML reports made no requests and reproduced the CLI
JSON. Extending an inline proof moved one selected lookup from column 56
to 61 without changing its identity. The automated browser suite also
checks that replacing a value after an emoji preserves the literal and proof.

```sh
python3 -m unittest tests.test_markup -v
python3 -m tools.acceptance markup
python3 -m unittest tools.browser_test -v
```

## v1.7 library directories and proof names

The [layout study](evidence/v1.7-layout.json) repeats the four builds in
[round 8](rounds.md) using two explicit
source directories. Each of the eight installed CLI reviews, including four
through Lake, counted three imports, five units and two excluded proofs.

| Revision | Score in both modes | Gate on errors |
| --- | ---: | --- |
| Complete program | 100 | Passed |
| Replace the imported predicate proof with `sorry` | 100 | Passed, zero changes |
| Also remove the station sign's String value | 69 | Failed, one COR001 at 11:22 |
| Repair the value and reflow the proof | 100 | Passed, one resolved |

The [library replay](evidence/v1.7-library-revisions.json) tested 1,752 files.
Every local program edge matched the separate file lookup using 30 source
directories from Verso. That included 1,134 earlier links and 1,227 later
links. Both revisions gained the same proof exclusion at `AnyStem.lean`
line 40. The directly imported `StemGenre` class explicitly returns `Prop`.
Both revisions kept all previous finding identities. Two additional
cohesion observations on each revision reflect a call to `flatten` inside
a loop and a field called `definitionIds` previously mistaken for a
function reference. All 11,617 SARIF
locations matched, and reversing input order under a different hash seed
reproduced the 30 report files byte for byte. Five additional possible
directories remain unconfirmed, including fixtures and separate test packages.

The [corpus](evidence/v1.7-corpus.json) and
[compiler study](evidence/v1.7-compiler.json) used the same inputs as v1.6.
The updated handling of `open … in` recognized two more proofs in Lean's
tests. The compiler-derived predicate list includes `Lean.Grind.OrderedRing`
in `tests/elab/grind_nat_semiring.lean` line 7 and
`Std.WP.MonadicWP.IsLaxDistrib` in `tests/verif/Verif/Init/Data/Nat/Big/Newton.lean`
line 61. [Five files](evidence/v1.7-cohesion.json) had changes in findings across
9,391 individually assessed files, including 145 programming examples.
Four had fields named like local definitions. One gained a real `evalAlt`
call as a dependency. All 1,406 compiler comparison positions still agreed.
The 108-proof edit replay kept all 194 findings. Twelve data holes and
twelve repairs produced the expected changes in both modes.

Independent retests covered a closer imported data type, selective opens,
optional quotes, scoped variables and a proof named like an imported type.
The [two-module test](../tests/test_import_names.py) checks seven data
holes and eleven proofs directly against Lean. Real CLI and loopback
reviews accepted 20,000 findings in one file, including a cycle observation.
One more failed on initial review. Ten focused navigation checks located
the path heading and guidance by keyboard or touch. Twelve browser journeys
and eight JSON re-exports also passed.

```sh
python3 -m unittest tests.test_source_roots tests.test_import_names tools.browser_layout -v
python3 -m tools.acceptance layout
```

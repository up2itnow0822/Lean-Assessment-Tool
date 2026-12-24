# Operating reviews from round 10

See [rounds 1–9](rounds.md) for the changes leading to v1.8.

## 10 · Moving assessment results into review tools · 2026-12-23

**Operating evidence.** The installed v1.8.0 wheel at `b0b9bcc` assessed a
four-file checkout. The filenames included spaces, non-ASCII characters,
brackets, a hash sign and literal percent escapes. A quoted identifier
contained an emoji before a finding. Source and trusted runs used a separate
working directory with the checkout as `--project-root`. Only purpose-written
test files were executed. Each mode produced seven [report bundles](evidence/v1.8-sarif.json).

| Test | Source findings | Trusted findings | Score in both | Exit in both |
| --- | ---: | ---: | ---: | ---: |
| Original, warning gate | 20 | 20 | 94 | 1 |
| Edit all three proofs, any new finding | 20 | 20 | 94 | 0 |
| Simplify a branch and leave a data hole, new errors | 20 | 21 | 69 | 1 |
| Recheck only the changed file with the hole | 14 | 15 | 69 | 0 |
| Repair the hole | 19 | 19 | 94 | 0 |
| Proof only | 0 | 0 | Unscored | 0 |
| Documented clean function | 0 | 0 | 100 | 0 |

All six dimensions were represented initially. The proof edits retained
all 20 findings in each mode. The partial review reported the three files
outside scope and omitted the score change. An unchanged error still
capped the score when the new-error gate passed.

**Market and research.** The [SARIF viewer](https://github.com/microsoft/sarif-vscode-extension)
supports navigation from results to source. GitHub's
[fingerprinting implementation](https://github.com/github/codeql-action/blob/main/src/fingerprints.ts)
(blob `14cf30e63`) decodes URIs and resolves relative names against the
source root. Those behaviors informed the location checks. Each log passed
the SARIF 2.1.0 schema. All 188 locations resolved to the expected file,
line and Unicode columns. [SARIF Tools](https://github.com/microsoft/sarif-tools)
3.0.5 produced matching CSV rows and severity totals, including the empty
reports. Projecting into Microsoft's [Python object model](https://github.com/microsoft/sarif-python-om)
1.0.4 and serializing again preserved messages, scores, locations,
fingerprints and baseline states. No reports were uploaded to GitHub.
Anvil had no outstanding feedback.

**Decision.** Keep the existing interoperable export and documented
checkout-root workflow. The consumer trials supplied no reason to add a
new integration or change the assessment. Empty round 1.

## 11 · Reviewing a large project and its imports · 2026-12-23

**New operating evidence.** The [capacity study](evidence/v1.8-capacity.json)
used the installed v1.8.0 CLI without Lean on its search path. Each of
100 generated groups had 200 files, one definition and one theorem per
file, a direct import in every second file and an intentional partial
list lookup in every twentieth file. These are synthetic workloads.

| Trial | Result |
| --- | --- |
| 20,000 modules, two Python hash seeds | Byte-identical JSON, 10,000 links and 1,000 lookup warnings in 15.4 and 15.7 seconds |
| Change all 20,000 proofs | 1,000 retained, no other changes, score 99 |
| Leave one program incomplete in the last module | One new error, all three configured gates failed, score 69 |
| Repair it | One resolved, 1,000 retained, score 99 |
| 2 MiB individual source and 128 MiB project | Accepted 64 files containing annotated tables, 64 programs and 64 proofs |
| List with 174,993 elements | Accepted at 350,000 tokens, one long declaration |
| One extra file, byte per file, byte per project or token | Exit 2 in each case, no partial report |

The [upstream scan](evidence/v1.8-headers.json) assessed the complete
`Init`, `Std` and `Lean` trees in one invocation. Two runs produced the
same 47,074,573-byte JSON. Lean's full and fast header parsers agreed for
all 2,701 files. We omitted the two implicit `Init` entries in `Lean.lean`
using `HeaderSyntax.imports` with `includeInit` disabled. All 7,173 direct
edges between assessed program files matched. The scanner also recorded
seven extra names in four modules, from `grind_annotated` and
`deprecated_module (since := …)` after the header.

Five original projects built with Lean 4.38.0-rc2 demonstrated the practical
consequences. In one, a selected `since.lean` with an unrelated data type
made a proof score 69 instead of the compiler-assisted 99. In another,
an unrelated predicate hid a real program hole in a targeted scan, giving
99 instead of 69. Other fixtures produced a duplicate warning, a false
cycle and a module named `import` in a pair of adjacent imports.

**Market and research.** [Ruff](https://github.com/astral-sh/ruff) reports
performance on large projects. [ESLint](https://github.com/eslint/eslint/blob/main/docs/src/use/command-line-interface.md)
offers incremental checks. [lean-metrics](https://github.com/AxiomMath/lean-metrics)
and [importGraph](https://github.com/leanprover-community/import-graph)
highlight dependency information. Lean's [module grammar](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Module/Syntax.lean)
specifies one identifier per import, with optional `public`, `meta` and
`all`. Anvil had no open feedback.

**Decision.** Fix the header boundary in v1.9. Use the compiler only as a
trusted reference. Keep the default source path independent of builds.
An on-disk cache would add invalidation and privacy risks. The measured
scans provide no evidence of a need for one. Reset the empty count.

## 12 · Reopening a saved assessment · 2026-12-23

**Operating evidence.** We extracted a [fresh v1.9 kit](evidence/v1.9-handoff.json)
under a path containing spaces and a non-ASCII character. All 190 checksums
matched. With an empty search path, the source and an isolated wheel
reproduced all five sample reports. Chromium at 320 and 1,366 pixels
matched the CLI on the original two files, a proof rewrite and a repair
using a total lookup. The first two scored 91 with nine findings. The
repair scored 93 with eight findings. Both working-copy downloads matched
the edited files. The originals stayed unchanged.

The 12 axe-core checks reported no automatic violations. The engine left
contrast and two icon labels for manual verification. The lowest measured
score-panel contrast was 9.05 to 1. The named pagination buttons worked
with Enter. Dismissing change details returned focus. This covers the
tested controls, with no claim of general accessibility conformance.

The offline HTML content loaded without requests when supplied directly
to the test browser. Browser policy blocked navigation to a local HTML
file. The same reviewer with only a saved JSON report had no workbench
entry point. **New assessment** accepts Lean files. Choosing the saved
report returned “Choose only .lean files.” A new scan also cannot recreate
a prior comparison if its sources or baseline are absent.

**Market and research.** [Lean web](https://github.com/leanprover-community/lean4web)
runs its language server remotely. [VS Code Lean](https://github.com/leanprover/vscode-lean4)
offers an editor workflow. Microsoft's [SARIF Viewer](https://github.com/microsoft/sarif-vscode-extension)
demonstrates reviewing existing analysis output. The [axe-core documentation](https://github.com/dequelabs/axe-core)
explains when incomplete checks require manual review. The README blob
prefixes were `6faaab19f789`, `56e9b1ad4d2e`, `fb81a604eafc` and `6fcd5b28ecbf`.
Anvil reported no open feedback.

**Decision.** Add a local read-only JSON report viewer to the workbench.
A saved assessment must preserve the original scores, gate and comparison.
The browser should read only a file chosen by the reviewer and make no
request with its contents. Reject malformed or unsupported data before
changing the active review. Keep the browser policy intact. Reset the
empty count for v1.10.

## 13 · One repair per programming dimension · 2026-12-23

**Operating evidence.** The [installed release study](evidence/v1.10-repairs.json)
used six original programs about venue bookings. For each, run the first
version, rewrite only a complete theorem and then fix one programming
issue. Compare each revision against the last one, gating on any new
finding. The table shows the affected scores before repair.

| Dimension | Change | Source | Compiler | After, both |
| --- | --- | ---: | ---: | ---: |
| Correctness | Give a natural number instead of a string | 90 | 55 | 100 |
| Conciseness | Return the Boolean flag directly | 96 | 96 | 100 |
| Formatting | Add spaces around a binder colon | 96 | 96 | 100 |
| Security | Remove an unnecessary unsafe declaration | 88 | 88 | 100 |
| Clarity | Document the public ticket-price function | 96 | 96 | 100 |
| Cohesion | Split eleven direct dependencies into two floor totals | 99 | 99 | 100 |

The compiler rejected the incorrect literal and returned 12 after repair.
The other five programs gave identical answers before and after their
repairs on the exercised inputs. All 12 proof-only comparisons preserved
the scores and finding identities. Each repair resolved one finding
without changing other dimensions. All 36 JSON and SARIF pairs validated.
All 24 reported locations and fingerprints matched. The 36 HTML payloads
and 72 text and Markdown decisions agreed. The proof-only marker was
absent from all 180 outputs. A rounded overall 100 still displayed the
failed gate when a new finding was present.

**Market and research.** Rechecked [Lean's linter API](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Linter/Basic.lean),
[lean-fmt](https://github.com/jcreinhold/lean-fmt),
[lean-cyclo](https://github.com/alok/lean-cyclo),
[lean-metrics](https://github.com/AxiomMath/lean-metrics) and the
[functional programming textbook](https://github.com/leanprover/fp-lean).
The evidence file records the source revisions. Anvil feedback was empty.

**Decision.** The decision, specific score and suggested repair were
consistent on each case. The exercises showed no need for automatic
rewrites, an additional complexity score or a dependency on a Lake build.
These small cases test sensitivity and isolation. They cannot establish
that the weights predict maintainability across teams. No supported
change emerged. Empty round 1.

## 14 · Review a selection offline and on paper · 2026-12-23

**Operating evidence.** Pass just three JSON files to a separate
installation with no compiler or source project. Shut down the server
and work offline at 320, 800 and 1366 pixels. In the
[handoff study](evidence/v1.10-handoff.json), all nine downloads matched
the originals. A reviewer could follow the failed gate even though the
score rose two points. All 58 resolved findings were reachable. The
compiler comparison kept a removed file out of scope. The unscored
proof-only review showed its failed minimum.

Filtering a 130-file comparison to new findings, advancing a page and
selecting the last error gave the expected rows on screen. On paper,
six rows appeared under a count of 146. The range and filter were gone.
Filtering to one file, errors, correctness and new findings also lost
that context. The Scope printout included the typed search string.
Chromium's A4 output confirmed these observations.

**Market and research.** The [SARIF extension](https://github.com/microsoft/sarif-vscode-extension)
emphasizes keyboard review and detail navigation. The
[SARIF SDK](https://github.com/microsoft/sarif-sdk) and the
[Lean extension](https://github.com/leanprover/vscode-lean4) address
interchange and source interaction. Checked the
[dialog guidance](https://www.w3.org/WAI/ARIA/apg/patterns/dialog-modal/)
and [axe](https://github.com/dequelabs/axe-core) for the interactive
handoff. The evidence file records source revisions. No open Anvil feedback.

**Decision.** Keep printing the chosen view. Identify the selection and
report totals wherever filters or pagination can hide results. Preserve
expanded evidence, omit control text and keep search input private.
The successful offline transfer provided no reason to add cloud storage
or a new interchange format. Reset the count for v1.11.

## 15 · A Lake application and parameter use · 2026-12-23

**Operating evidence.** A new [three-library booking exercise](evidence/v1.11-freight.json)
put five modules in three source directories, one containing a space.
Four separate Lake projects built, including one with a missing
implementation that produced a warning. The original program, a proof
rewrite and the repair gave the same five results. Each assessment mode
scored these versions 99. Both dropped to 69 on the unfinished program
and failed the error gate. Selecting just three files correctly put an
older finding outside the comparison. All 14 bundles preserved the
correct program locations across 28 SARIF results and omitted the private
proof marker.

The compiler-backed assessment also suggested removing an argument whose
only use had just been replaced by `sorry`. A separate exercise with
twelve definitions produced twelve unused-parameter observations. Three
of those parameters changed the returned value on the exercised inputs.
Five were in unfinished implementations. An earlier binder stayed hidden
when a new local variable had the same name.

For example, `def reuse (load : Nat) : Nat := by assumption` returned 1
and 7 on inputs 1 and 7. The assessor suggested removing `load`.
In `def shadow (load : Nat) : Nat := let load := 4; load + 1`, the result
was always 5. Lean identified the unused parameter. The assessor missed it.

**Market and research.** Checked [Lake library configuration](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/lake/Lake/Config/LeanLibConfig.lean),
[lean-action](https://github.com/leanprover/lean-action),
[lean-metrics](https://github.com/AxiomMath/lean-metrics),
[importGraph](https://github.com/leanprover-community/import-graph) and
[Jixia](https://github.com/frenzymath/jixia). Lean's
[unused-variable linter](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Linter/UnusedVariables.lean#L393-L431)
examines elaborated bodies and defers on errors or placeholders.
Its [extra linter](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Linter/Extra/UnusedDecidableInType.lean#L180-L188)
distinguishes free variables outside proofs. No open Anvil feedback.

**Decision.** Use the compiler's parameter identity and data evidence.
Do not recommend removing a parameter until the implementation exists.
A placeholder in an excluded proof must not change a program decision.
Keep the source-only path free of compiler calls. Reset the count for v1.12.

## 16 · Executable program checks · 2026-12-23

**New operating evidence.** The [installed v1.12 study](evidence/v1.12-assertions.json)
used six definitions for processing readings. For each of 13 lists of
length zero through two on the alphabet {0, 1, 4}, we checked the final
reading, three threshold queries, four window lengths, pairing and swapping.
A bounded reading added a 131st assertion. Expected answers were computed
before running Lean and the two assessment modes. Five variants produced
655 checks. Lean agreed with all the expected outcomes.

Changing the last reading to the first and treating the threshold as
inclusive broke 21 checks. The installed trusted assessment scored
correctness 100, returned no findings and exited 0 with `--fail-on error`.
An edit confined to proofs left the same 21 discrepancies. Repairing the
functions yielded no visible resolutions. In 14 smaller programs, three
errors were attributed to an adjacent declaration. A file containing only
`#guard (5 : Nat) + 1 == 7` passed the error gate. An ill-typed assertion
generated two compiler diagnostics for one check.

**Research.** Lean's [command definition](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/Guard.lean#L112-L127)
and [implementation](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Tactic/Guard.lean#L155-L168)
show that `#guard` evaluates a Boolean. A decidable proposition can be
converted to a Boolean. The evaluator supplies no proof. The
[CSLib test](https://github.com/leanprover/cslib/blob/347b3f4889e0aa5c21dd66865c61232ef60396d8/CslibTests/Query.lean)
checks eight results. [Batteries](https://github.com/leanprover-community/batteries/blob/main/BatteriesTest/array_scan.lean)
also uses it. We inspected both as text, along with two Lean test modules
and one textbook module. No third-party code was executed.

**Market.** The [textbook](https://github.com/leanprover/fp-lean/blob/main/book/FPLean/GettingToKnow/Polymorphism.lean)
inspired the collection exercises. [LSpec](https://github.com/argumentcomputer/LSpec)
supports Boolean tests and [Plausible](https://github.com/leanprover-community/plausible)
can search for counterexamples. The failed gate needs evidence Lean
already has. There was no evidence to justify adding a test framework.
Anvil had no open feedback.

**Decision.** Count recognized checks separately and report actual
compiler failures on their own lines. Never infer a pass from silence.
A diagnostic may have been consumed by `#guard_msgs`, or an error inside
a proof may have prevented evaluation. Avoid exporting the expression
that Lean quotes in the error. Keep the six scores independent of the
number of successful assertions. Open v1.13 and reset the count.

## 17 · Proof arguments, delayed goals and rounding · 2026-12-24

**Operation.** The [v1.13 observations](evidence/v1.13-inputs.json) cover
four layouts of a warehouse program checked by Lean, with
six operations each, using one or two files and open or qualified names.
For every layout the installed v1.13 source scan charged nine proof
arguments after editing just those arguments. The score fell from 100
to 69 and stayed there after repairing six program errors. The trusted
scan charged none. On 300 uses of 30 signatures, source review reported
all 392 proof holes as errors. It also charged 26 of 34 evidence inputs
on 16 standard library operations in two calling forms.

Lean computed the expected 196 numeric fields from 144 definitions
with delayed goals. After introducing missing values and proofs,
source review charged 138 proof positions. Trusted review missed 47
exact program positions and produced 34 errors elsewhere, including
fallbacks at declaration headers. A library inventory distinguished
33 proof goals in 20 clauses from ordinary cleanup blocks. Source
review left 673 tokens in the proof clauses outside its exclusions.
Separate controls interleaved `try … finally` and `where finally`.

**Score gates.** For one partial access among 96 units, the exact
deduction is 9.6 divided by 19.2. Ties to even gives zero. A rounding
error charged one point and failed a minimum of 100. Seven of ten
exact ties in the independent sample failed the gate in both modes.
The 20 neighbouring sizes in source mode agreed with rational arithmetic.

**Market and research.** [Jixia](https://github.com/frenzymath/jixia)
extracts elaborated symbols and tactic information. Lean distinguishes
[delayed goals](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Term.lean#L857-L868)
from [cleanup actions](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Do/InferControlInfo.lean#L244).
[lean-fmt](https://github.com/jcreinhold/lean-fmt) checks preservation
when formatting. [SonarQube](https://github.com/SonarSource/sonarqube)
uses quality gates. These checks reinforced the value of stable,
explainable decisions on program changes. Anvil had no open feedback.

**Decision.** Use visible input types before grading, retain the
specific goal served by a tactic and keep cleanup actions executable.
Use exact arithmetic for new gates. Verify older saved results by the
rules used to produce them. Open v1.14 and reset the count.

## 18 · Imported arguments and name resolution · 2026-12-24

**Operation.** The [installed v1.14 observations](evidence/v1.14-names.json)
cover 45 reads of maps and sets. Lean checked every answer with
both `import Std` and narrower data structure imports. Changing only
the 45 proof arguments lowered the source grade from 100 to 69 in
each layout. Later proof edits caused 27 surviving data errors to
appear new. Three of 14 additional proof arguments in string and
conversion examples also drew errors. Trusted assessments kept the
original grades and distinguished all data positions.

**Identification.** Both modes failed the error gate on 78 numeric
controls. The names of the parameters and local values accounted
for 122 spurious findings. Six APIs referenced as inert function
values were checked by definitional equality using ten forms per
API. Both modes found only 18 of 60 references and flagged six
other declarations among 24 controls. On nine files from the Lean
distribution the compiler resolved 14 such references. The tool
recognized five. No referenced operation was invoked by the examples.

**Market and research.** [Jixia](https://github.com/frenzymath/jixia)
provides elaborated symbol information. [lean-metrics](https://github.com/AxiomMath/lean-metrics)
uses module dependencies. Lean's [name lookup](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/ResolveName.lean)
and [reference tracking](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Server/References.lean)
show how to separate spellings and declarations. [HashMap](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Std/Data/HashMap/Basic.lean)
and [TreeMap](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Std/Data/TreeMap/Basic.lean)
show the argument types. Anvil had no open feedback.

**Decision.** A programmer should be able to open a namespace,
rename a parameter or finish a membership proof without changing
the assessment of unrelated code. Use available declarations and
their scopes, keep the offline path free of project execution and
check semantic identity where Lean supplies it. Open v1.15 and
reset the count.

## 19 · Classroom review and simplification · 2026-12-24

**Operation.** A separate author read the public rubric and prepared
five versions of a print kiosk assignment and an answer key before any
assessment. The [installed v1.15 results](evidence/v1.15-campus.json)
matched all scores and counts. Clean, proof-only and repaired work
scored 100. Six faults across the six dimensions produced 98 in source
mode. Trusted mode caught a failed discount check and scored 69.
Changing two proofs left both results unchanged. Both faulty
implementations charged 1,856 cents for an order costing 1,721.
Of 256 extra cases per submission, each faulty version failed all
64 cases at the threshold. Every other answer matched. The key left
the declaration for the assertion blank. The report identifies
`#guard` itself, which also avoids blaming another definition.

**Advice.** Four coordinates fell on `then` where the instructor
targeted `if`. The rubric accepts either on the same line. In six
follow-up cases the editor selected `then`, twice with only
`then …` visible in the report. Both modes missed two nested
branches and incorrectly suggested simplifying three calls to
functions named `id` and four conditions involving shadowed values.
Lean confirmed their results. Removing a test with a nested action
also kept a fee of nine but lost a counter increment. Even in pure
code, [Nat.eager](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/WF.lean#L560-L565)
uses identical branches to control reduction.

**Market and research.** [Lean autograder](https://github.com/robertylewis/lean4-autograder-main)
compares Lean definitions. [LeanTest](https://github.com/tim-br/LeanTest)
organizes test suites. [Lean evaluates assertions](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Tactic/Guard.lean#L155-L167)
and distinguishes [constructor-like variable names](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Linter/ConstructorAsVariable.lean).
Its [nested action elaborator](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Do/NestedActions.lean)
shows why the test can have an effect. [HLint](https://github.com/ndmitchell/hlint)
documents cases where rebound syntax changes a suggestion's meaning.
Anvil had no open feedback.

**Decision.** Point to the expression the reader can change. Use name
resolution and visible evaluation effects to avoid harmful suggestions.
Keep the limits explicit. Preserve existing assertion attribution.
Open v1.16 and reset the count.

## 20 · Reviewing a project in the browser · 2026-12-24

**Operation.** We reviewed 49 files from [CSV](https://github.com/Proven-Commons/csv/tree/9d15dc85f786e7b99b2bb6c6e6b72db79ee1c9b4),
[Tabular](https://github.com/nathanial/tabular/tree/e8d822d55d865dd837f43e0a7beabb3754fe53e6) and [ParseIt](https://github.com/fgdorais/lean4-parseit/tree/ef1ef229e1bdf3d05afef26249dab75e4b840022).
The [installed v1.16 results](evidence/v1.16-projects.json) cover 14 CLI
runs and 70 exports. No project code ran. The header parser saw 92
explicit imports, 80 of them inside the three source trees. With both
endpoints restricted to program files, the scanner found the expected
32 direct links. Reversing input order and changing the hash seed left
the reports byte-identical. Seventeen proof changes preserved all
scores and finding identities. Introducing one missing program value
per project produced three failed error gates. Each repair cleared the
corresponding error.

**Browser.** At 1,366 and 320 pixels, choosing the same individual
files dropped their parent directories. In CSV one program link
disappeared. In Tabular all 20 disappeared. The six scores still
matched but the finding identities and working copies differed.
ParseIt had eight repeated filenames, including three `Basic.lean`
files, and could not be selected. All six saved CLI reports reopened
and exported intact offline. In eleven direct loopback requests with
relative names, all assessments agreed with the CLI apart from the
CLI gate. The ZIP export rejected every set of nested names.

**Market and research.** [The Lean extension](https://github.com/leanprover/vscode-lean4/blob/master/vscode-lean4/manual/manual.md#L664)
uses an open project folder. [Lean Metrics](https://github.com/AxiomMath/lean-metrics)
derives dependencies from built projects. [Lean 4 Web](https://github.com/leanprover-community/lean4web)
uses a server to run Lean. We can recover the local project structure
in source review from [browser relative paths](https://developer.mozilla.org/en-US/docs/Web/API/File/webkitRelativePath).
The [entries API](https://wicg.github.io/entries-api/#names-and-paths)
defines relative components and [Python's ZIP guidance](https://docs.python.org/3/library/zipfile.html#zipfile.ZipFile.write)
explains why names in an archive must be relative. Anvil had no open
feedback.

**Decision.** Give the reviewer a folder choice and show its scope
before submission. Preserve the same names when comparing an edit or
saving the working copy. Use ordinary file selection and pasted text
for independent inputs. Retain the 100-file limit and the 2 MiB request
limit. Larger reviews already have the CLI and offline report viewer.
Open v1.17 and reset the count.

## 21 · Course exercises with local notation · 2026-12-24

**Operation.** Before running v1.17, we classified all 97 occurrences
of `sorry` in 25 files from [UC San Diego CSE 230](https://github.com/ucsd-cse230/wi25/tree/c3547c8f87c81e7060069d846e79ae2fca358129/code).
The [course review](evidence/v1.17-course.json) covers 10,220 lines,
six CLI runs, all 30 exports and ten browser submissions at two widths.
All course code stayed inert. Five occurrences were in comments, 82
were in proofs and ten were in program bodies. The scanner reported
eleven errors. It included a [typing judgment](https://github.com/ucsd-cse230/wi25/blob/c3547c8f87c81e7060069d846e79ae2fca358129/code/Cse230wi25/full/L10Types.lean#L471-L481)
containing a second operator. Replacing the ten program holes left a
failing fresh error gate. The comparison gate passed because the
remaining error already existed. Editing the proof alone had changed
its identity and failed the comparison gate.

**Further checks.** We inspected the six anonymous examples that were
scored as programs. All six were proofs, including five with complete
bodies. [Changing those bodies](evidence/v1.17-judgments.json)
introduced twelve findings. A separate original program with eleven
placeholders let us check the converse with Lean 4.38. The trusted
assessment reported the four data holes. Source review missed two of
them and reported seven proofs. The two missed types each passed a
relation as a parameter to a data type.

**Market and research.** The [Gradescope autograder](https://github.com/robertylewis/lean4-autograder-main)
checks declarations including functions and theorems. [Lean Game](https://github.com/leanprover-community/lean4game/blob/main/doc/game/writing_exercises.md)
supports proof exercises. Here the same submission contains both kinds
of work and the requested assessment concerns only the programs.
[Lean's notation reference](https://github.com/leanprover/reference-manual/blob/release-2025-03-28/Manual/NotationsMacros/Notations.lean#L69-L79)
distinguishes the precedence of a form from that of each operand.
[Operator expansion](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Elab/Mixfix.lean#L19-L31)
specifies the left and right limits. For unannotated operands the
[target parser](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Basic.lean#L1811)
accepts precedence zero. We compiled an example containing an operator
below the named `min` of ten. Anvil had no open feedback.

**Decision.** Use the enclosing result to classify a declaration.
Follow direct local expansions, arguments and predicate aliases where
the evidence determines the result. Keep uncertain data visible.
Proof grading and executing course files are outside scope. Open v1.18.

## 22 · Following refactors and reading the policy · 2026-12-24

**Operation.** We used installed 1.18.1 at `44705c4` in source mode.
The [snapshot study](evidence/v1.18-changes.json) compared the changed
Lean files in five commits to their first parents. It checked all five
formats, reversed the direction and repeated the runs. All 60 offline
views reopened correctly. In [Batteries #1953](https://github.com/leanprover-community/batteries/commit/7ba4661f277cdc045ea79657531f4ad15bfce3da)
the same comma in `List.toAssocList` moved from
`Batteries/Data/AssocList.lean:265` to
`Batteries/Data/AssocList/Basic.lean:183`. The report said one
resolved and one new, with no way to see the connection.

**How often could that matter?** In seven further public refactors,
657 warnings on unique declarations matched across paths by identical
declaration lines, rule, message and relative location. The earlier
locations accounted for 20 resolutions and 637 observations outside
the new scope. The [Verso split](https://github.com/leanprover/verso/commit/2ff33510b422fd6f471e09c0c8ca76274dfecbd2)
alone accounts for 614. These examples deliberately emphasize large
splits. They cannot estimate prevalence or establish Git history.
In 28 [independently labelled examples](../tests/fixtures/moves.json)
all 60 warning positions and three same-path continuations agreed.
The 13 plausible links across files needed manual reconstruction.
A separate agent wrote these synthetic programs and labels before
running the assessor. Only the introductory description of the
labels has been clarified since the study.

**Scoring.** In the [policy study](evidence/v1.18-policies.json), 30
assessments of three Lean projects agreed with all 1,085 independent
calculations. Three incompatible baselines were rejected. The pattern
`*Test*` cut the LeanSearchClient review from eight files to four.
None of 48 applicable offline views disclosed the pattern or the
adjusted rule limits. A score of 94 passed the overall threshold of
94 yet failed when the formatting floor rose from 80 to 81. Readers
need the exact settings to reproduce a pass as well as a failure.

**Market and research.** [GitHub code scanning](https://github.com/github/docs/blob/main/content/code-security/reference/code-scanning/sarif-files/sarif-support.md#L36-L44)
uses paths and partial fingerprints for tracking.
[reviewdog](https://github.com/reviewdog/reviewdog#filter-mode)
lets a team focus on changed lines. The longitudinal study by
[Luo and Wang](https://arxiv.org/abs/2612.02546) separates disappearance
from repair. Those results concern other languages. The Lean cases
above supply the local evidence. [ESLint](https://eslint.org/docs/latest/use/command-line-interface#--print-config)
lets users inspect effective configuration. [Ruff](https://docs.astral.sh/ruff/configuration/)
makes exclusion patterns explicit. Anvil recorded no open feedback.

**Decision.** Offer a possible link after ordinary path comparisons
only when the remaining evidence is unique on each side. Leave the
new finding visible to the gate. Include the active policy with the
score even when the viewer lacks the project. Open v1.19 for both.

## 23 · Documents inside Lean programs · 2026-12-24

**Operating evidence.** In [an earlier Verso program](https://github.com/leanprover/verso/blob/2ff33510b422fd6f471e09c0c8ca76274dfecbd2/Main.lean#L27-L32),
`main` prints a document. Installed v1.19 reported an incomplete Lean
declaration at the word `example` in the first sentence. A review
with `--fail-on error` failed at a score of 69 even though that word is ordinary prose.

We [marked 567 regions](evidence/v1.19-documents.json) in 332 files
from that snapshot, current Verso and the supplied manual. The labels
use physical marker lines and stop positions. A raw string, a block
comment and a fixture that combines multiple editor sessions were set
aside. The installed release counted 32 declarations inside documents
and issued 49 findings there. Blanking the document bodies changed 19
file assessments. Replacing them with code-like text and punctuation
changed 61. All 123 sections of the supplied manual stayed clear.

The compiler comparison used separate, original examples. We built
[Verso's actual parser](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/verso/Verso/Doc/Concrete.lean)
in a local offline environment. We kept seven rejected drafts separate
from the positive set. The minimal genre had no handler for a named Lean example,
and an open comment at a command boundary was rejected. On 18 accepted
files the compiler warned about exactly the 30 deliberately missing values.
Both the static and trusted assessments missed four of these and flagged
five `sorry` tokens in illustrative code. No user feedback was recorded.

**Other tools and research.** [LeanInk](https://github.com/leanprover/LeanInk)
feeds Alectryon a visualization of Lean code. [Tree-sitter Lean](https://github.com/julian/tree-sitter-lean)
targets editor tooling. The [reference manual](https://github.com/leanprover/reference-manual)
intentionally type-checks examples during its own build. Those tasks do
not settle which functions to include in a review of the surrounding
program. [Burke's literate programming environment](https://arxiv.org/abs/2608.24644)
distinguishes prose from executable blocks in its grammar. Its use here
is a design comparison. The exact delimiters and legal forms come from
Verso, including its [comment tests](https://github.com/leanprover/verso/blob/95df61b455b669bba319f2b0600dfbae8c47fe79/src/tests/VersoTests/CommentSkipping.lean).

**Decision.** Open v1.20. Recognize the supported document boundaries
before normal tokenization can interpret prose as a proof, command,
comment or string. Preserve the program around the document, including
code on a closing line. Show the document start in scope. Do not load
the site's dependencies, evaluate its samples or add a document score.

## 24 · Reading a program from the report · 2026-12-24

**Operation.** The [1.20 measurements](evidence/v1.20-review24.json)
cover the installed wheel. In the manual's `Manual/Meta/Syntax.lean`
we tried to inspect `Manual.syntaxKind.inlinedescr` at line 1529.
It uses three local definitions. The saved file pane ended at entry
100. The declaration we wanted was number 119. Opening JSON was the
only way to see its complete row.

Of the 9,246 readable files, 100 had more than 100 declarations.
Those files contained 36,433 rows, including 26,433 beyond the cutoff.
Twelve stress fixtures accounted for 19,812 hidden rows. Lean's
`src` tree alone had 4,170 hidden rows, including 1,509 with distinct
names referenced elsewhere in the file. Six standalone reports reproduced
the cutoff at both 320 and 1,366 pixels.

In the submitted CSLib tree, we selected the first 310 and last 311
of 401 paths in sorted order. The workbench reported the right scopes.
The changes dialog left out 81 paths in each direction. Scope could
find a known name but offered no way to inspect all 401 in order.

**Programs.** An independent author supplied clean, edited and repaired
telescope planning exercises before seeing an assessment. One interlock
returned `false` when blocked and `true` otherwise. Another function
divided by sixty on both branches. Neither received a concise alternative.
Both modes missed all 80 inversions and 72 repeated calculations in the
follow-up. We verified the examples and controls against 2,254 concrete
comparisons with Lean. We also checked 288 layout cases. Neither mode
identified the 16 deep indents or 16 long gaps.

We observed a separate limit on what an assessment can infer. An
exposure plan should allow a pause **between** frames. Both modes
accepted a program charging for an extra interval. When we added 13
expected results to a review copy, trusted mode found both timing
errors and a separate altitude error. Explicit requirements provide
a better test of these decisions than a rule about arithmetic spelling.

**Market and evidence.** Lean's [document symbols](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Server/FileWorker/RequestHandling.lean#L317-L375)
and [references](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Server/References.lean#L287)
use a live language server. [lean-metrics](https://github.com/AxiomMath/lean-metrics)
inspects built dependencies. [Wurzel Gonçalves and colleagues](https://arxiv.org/abs/2503.21455)
observed ten experienced reviewers on 25 reviews. Participants switched
contexts to navigate or test changes. This motivates verifying the
entire path in a single report. It does not establish a time saving for Lean.

[HLint](https://github.com/ndmitchell/hlint/blob/086bf4430362ccced79ba2363840952eec67382a/data/hlint.yaml#L423-L424)
distinguishes both Boolean orders in Haskell. In Lean, a test may be
a proposition, a value or an action. The name `true` can also be local.
[lean-fmt](https://github.com/jcreinhold/lean-fmt) offers canonical formatting.
The [Lean standard library guide](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/doc/std/style.md#L154-L156)
uses two spaces for declaration bodies. A preliminary raw-line survey
found two indents of eight or more among 14,694 candidate headers and
no gaps above three among 4,867 nearby definitions. These are sample
distributions. Lean imposes no such numeric bounds.

**Decision.** Build v1.21. Expose complete lists, visibility and local
relationships. Keep uncertain references explicit. Report only the
narrow branch and layout cases tested here. Avoid automatic rewrites,
guesses about measurement units, a name-length penalty or a declaration
of dead code from an absent incoming link. Demonstrate how to check
requirements on trusted review copies. Keep the project name consistent
across the command, guide and workbench while retaining compatibility
with existing reports and integrations.

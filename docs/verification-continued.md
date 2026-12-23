# Verification from v1.8 onward

See the [earlier verification record](verification.md) for versions 1.0 through
1.7 and the [source inventory](sources.md) for the pinned inputs. All figures
are measurements on the named revisions and examples. The scope excludes
judging a proof's correctness or quality.

See [v1.12 parameter and program checks](verification-parameters.md) for the
compiler evidence, the Lake application and independent replays.

## v1.8 programming exercises

### A proof edit must preserve a programming assessment

The [teaching lab](evidence/v1.8-lab.json) contains 17 files from the University
of Cagliari's [programming languages course](https://github.com/informatica-unica/pl-lean/tree/93b653419861de53fff995df8f14d847e7b787ce).
These are exercises with intentional blanks. We verified the Git blob IDs and
processed the files as text, without executing the course or any of its imports.
The manifest records the input digests and all 23 selected example ranges.

| Source review | Selected proofs excluded | Error findings | Changes on the 23 edits | Score before and after |
| --- | ---: | ---: | --- | --- |
| [v1.7](evidence/v1.7-lab.json) | 0 | 182 | 13 new, 2 resolved | 69 → 68 |
| v1.8 | 23 | 179 | 0 new, 0 resolved, 618 retained | 68 → 68 |

Each of the three earlier error locations belonged to a proof. After the
change, the original uncompleted programs still failed the absolute error
gate. The one-proof revision, its reversion and the bulk rewrite passed the
regression gate. Both the overall result and all six dimensions remained
unchanged. No student submission or grade was altered.

Run the following with a local copy of the pinned checkout. The study
checks the digests and edits copies in memory.

```sh
python3 -m tools.course_study /path/to/pl-lean
python3 -m tools.acceptance coursework
python3 -m tools.acceptance records
```

### Evidence from Lean

The [36-module comparison](evidence/v1.8-compiler.json) covers 1,001 program
positions and 1,333 proof positions. The static engine matched all 2,334.
Lean returned no compilation errors or missing metadata in that sample.
The additional modules exercise order relations, quantified laws, inherited
records and Boolean tests on typed receivers. Selection was deliberate.
The match rate cannot be extrapolated to other libraries or syntax extensions.

In addition to definition metadata, the trusted bridge retrieves the name
ranges of local inductive declarations, including structures and classes.
It reads the result sort after parameters from Lean's environment. This
added 32 data and 70 proof positions on the same 36 inputs. The first
comparison including these positions found eight mismatches. After the
fixes, two full comparisons produced identical records.

The following command executes the compiler. Use the official pinned
release in a trusted working directory.

```sh
python3 -m tools.semantic_oracle --extended --relations --records --trusted-reference /path/to/lean4-4.38.0-rc2
```

### What changed on the source corpus

The [full source study](evidence/v1.8-corpus.json) assessed each readable file
individually. The three reference trees contained 9,246 such files with
102,193 program units and 99,257 excluded proof declarations. Both engines
covered all 19 expected multiline proofs in the Lean folding fixtures.

| Source | Files | Program units | Excluded declarations | Embedded exclusions | Uncertain regions |
| --- | ---: | ---: | ---: | ---: | ---: |
| CSLib | 401 | 2,379 | 4,653 | 295 | 259 |
| March 2025 manual | 158 | 602 | 1 | 5 | 0 |
| Lean 4.38.0-rc2 | 8,687 | 99,212 | 94,603 | 4,526 | 2,156 |
| Additional textbook | 145 | 1,966 | 361 | 63 | 29 |

The [comparison with v1.7](evidence/v1.8-projection.json) covers all 9,391
files, including the textbook. It lists changed declaration lines and the
affected rules, names and locations. Counts depend on the fixtures. Many
of Lean's own tests intentionally include errors.

- The comparison found 928 further excluded declarations and 19 previously
  excluded program units. The latter include a dependent pair and custom
  equality or equivalence notation for types carrying data.
- Findings changed in 89 files. Of 298 removed observations, 240 were on
  excluded declarations, 53 on lines with embedded exclusions and three
  were module findings after the program graph changed. Two more had the
  same rule and source location but a new identity after the surrounding
  program text changed. Those two account for two of the 24 additions.
- Of 97 removed COR001 identities, 49 were in excluded declarations and
  47 on lines with embedded evidence, including the second tactic of a
  bound proof in `heapSort.lean`. The other error remained at the same
  location with a new identity. In `implicitReducibleFunctorComp.lean`
  line 82 still reports the missing application. Line 83 is a proof of
  naturality and no longer counts against the program.
- During review a constructor name and a documentation comment changed
  the apparent indentation of record fields. Separate tests verify both
  the program holes and the one-based columns after ignoring these
  layout differences.

### Independent controls

- [Record fields](../tests/test_record_fields.py) covers data and proposition
  fields that shadow outer declarations, named constructors, typed defaults,
  changes to proof tactics and data methods beside proof terms. The cases
  include both types of separators, term-level bindings, an explicit sort,
  a record update and a constructor from another file.
- [Inferred types](../tests/test_inferred_types.py) covers a relation that
  returns data as well as relations that return propositions. A user type
  with the same name as the standard `Trans` remains distinct.
- [Coursework](../tests/test_coursework.py) checks ordinary, named and
  explicit type arguments, notation changes across sections, local definitions,
  Boolean tests, specifications and proof edits in the same declaration as
  a program issue.

```sh
python3 -m unittest -v tests.test_record_fields tests.test_inferred_types tests.test_coursework
```

At `dc58fe7`, the independent reviewers reproduced the correct locations of
the two unfinished methods in both modes. The new data error failed the
warning gate. Four paired proof-only comparisons preserved all six scores
and the finding identities. All 60 exports omitted the proof markers.
The preceding review checked 13 record pairs and four standalone controls
in both modes. The inheritance review covered accented names, three
compiler-recognized structure headers, two forms of field access and
three genuine data holes.

### Repeating the operating studies

The [library revision check](evidence/v1.8-library-revisions.json)
assessed 1,752 files across six snapshots of Lean CLI, quote4, ProofWidgets
and Verso. We used the same pinned inputs as in v1.7, verified JSON and
SARIF against the schemas and checked all 11,609 locations against the
source. The 30 reports matched byte for byte with reverse path order
and a different hash seed. Both Verso import counts still agreed with
an independent lookup, at 1,134 and 1,227 links.

Each quote4 snapshot gained two excluded proof declarations. Four formatting
observations disappeared per Verso snapshot after projecting out Boolean
evidence. A `panic!` observation in `PublicName.ofString!` retained
its location but acquired a different fingerprint after the surrounding
proof text was removed. Comparing library revisions within this release
found zero additions or removals on files whose bytes were unchanged.

The [108 proof rewrites](evidence/v1.8-proof-edits.json) retained 194
observations in both modes. Twelve data changes lowered the score from 93
to 69 and their repairs restored 93. The [two-library package](evidence/v1.8-layout.json)
kept all three imports across eight reviews. The proof-only revision preserved
100 in both modes. Its real data error scored 69, failed the gate and resolved after repair.

## v1.9 imports and visible names

An import determines whether a name denotes a program, a proposition or
evidence for a proposition. Reading an extra import can therefore change
the result of a code review. This happened in v1.8 when a module deprecation
notice happened to mention words that also named selected source files.

### Import spelling, positions and dependencies

We assessed the six paths below together with the installed package
from `a3f6a44`. We ran the source scan without Lean or Lake on its search
path. The second run used a different Python hash seed. Both JSON files
had [the same digest](evidence/v1.9-headers.json).

```sh
cd /path/to/lean4-4.38.0-rc2/src
lean-assess Init Std Lean Init.lean Std.lean Lean.lean --project-root . -f json -o review.json
```

The [header comparison](../tools/header_study.py) uses Lean's full parser
as the reference and records any disagreement with the fast import scanner.
The two parsers agreed on the official modules. The counts omit implicit
imports of `Init`. All positions are one-based Unicode line and column numbers.

| Measurement | v1.8 | v1.9 |
| --- | ---: | ---: |
| Source files | 2,701 | 2,701 |
| Expected explicit imports | 11,973 | 11,973 |
| Extra imports | 7 | 0 |
| Files with different import lists | 4 | 0 |
| Files containing assessed programs | 2,105 | 2,090 |
| Direct links between those files | 7,173 | 7,077 |
| Incorrect links for the corresponding set of program files | 0 | 0 |

The change in the file set reflects improved proof classification. A
module that only forwards names can affect lookup without creating a
direct link between its clients and its own dependencies. All 11,973
imports matched in order and at their source positions. The graph comparison
used independent path lookup on the programs in each run.

In 95 further Lean-accepted header cases, the installed scanner matched all
150 import positions and the duplicate decisions. The five small projects
in the [header record](evidence/v1.9-headers.json) reproduce an accidental
proof failure, a missed data error, an extra duplicate, a false cycle and
adjacent imports. Both modes now give the same five outcomes. The proof
case passed with 99 and the data case failed with 69. All five formats in
both modes kept the program immediately following a quoted import.

### What the compiler confirmed

The [library study](evidence/v1.9-library.json) selected positions from the
installed Lean library before consulting either report. It looks for an
unambiguous selection immediately following a declaration keyword, or the
keyword for an anonymous instance. At each selected line it requires a
unique program or proof region, checks the compiler's classification and
compares any explicit program name. A missing declaration fails the check.

| Result on 2,333 files | v1.8 | v1.9 |
| --- | ---: | ---: |
| Proofs counted as programs | 276 | 0 |
| Missing programs | 8 | 0 |
| Incorrect program names | 297 | 0 |
| Agreements out of 86,277 | 85,696 | 86,277 |

The sample includes 38,005 programs and 48,272 proofs. It excludes 35,859
other records, including generated declarations and spellings the selector
cannot match. The [reference program](../tools/LibraryOracle.lean) reads
the installed compiler records. These totals describe a selected sample.
They do not measure accuracy on arbitrary metaprograms, custom syntax,
uncompiled dependencies or proof terms embedded within program bodies.

Separate elaboration studies compared [36 modules read in isolation](evidence/v1.9-compiler.json)
and [68 modules read in project context](evidence/v1.9-project.json). The
first matched 1,001 program and 1,333 proof positions. The second matched
2,149 program and 13,509 proof positions. The samples overlap. For the
trusted commands and setup, see [the developer guide](../CONTRIBUTING.md#compare-module-headers-and-compiled-declarations).

### Scope and independent review

- [Import visibility](../tests/test_import_visibility.py) and
  [re-exports](../tests/test_reexports.py) check public signatures,
  implementation bodies, private names, forwarding files and cycles.
  [Imported types](../tests/test_imported_types.py) covers data defaults
  and evidence-bearing fields.
- [Export tests](../tests/test_exports.py) cover aliases reached through
  earlier opens and other exports. The original target must still be
  visible. Relative declarations enter their parent namespace.
  Absolute names retain their lexical environment.
- [Library boundaries](../tests/test_library_boundaries.py) cover captured
  delimiters, modifiers inside qualified names, class abbreviations and
  overloaded relation syntax. Source mode is deliberately tolerant of
  some nonstandard letter forms. Lean can require quoting even when this
  scanner returns a name.

Independent code review compiled 23 inputs. Both modes agreed on the
12 original data error locations. Three additional proof edits preserved
all 20 finding identities and the scores. Independent security review
compared seven files in both modes and all five formats. None of those
70 exports exposed the selected proof markers. A new data hole failed
both gates. These are controls for specific examples. Review reports
before sharing because diagnostics and program identifiers can be sensitive.

### Operating checks

The [individual-file study](evidence/v1.9-corpus.json) covered the reference
trees and the additional textbook examples. Both modes covered all 19
expected multiline proofs in the folding fixtures.

| Source | Files | Program units | Excluded declarations | Embedded exclusions | Uncertain regions |
| --- | ---: | ---: | ---: | ---: | ---: |
| CSLib | 401 | 2,379 | 4,653 | 295 | 259 |
| March 2025 manual | 158 | 602 | 1 | 5 | 0 |
| Lean 4.38.0-rc2 | 8,687 | 98,876 | 94,948 | 4,492 | 2,137 |
| Additional textbook | 145 | 1,964 | 363 | 63 | 29 |

The [file comparison](evidence/v1.9-projection.json) changed at least one
measured property in 155 of 9,391 files. Findings changed in 82. Of 347
newly excluded declarations, 243 were in 32 official library modules.
Elaboration confirmed all 243 as proofs. The bridge lacked metadata on
18 other entries in those modules. The remaining 104 newly excluded
declarations were in regression fixtures or textbook examples. Those
were reviewed as source only.

The [course study](evidence/v1.9-lab.json) retained all 618 findings and
the score of 68 after editing 23 proofs across the 17-file lab. The
[generated study](evidence/v1.9-proof-edits.json) repeated 108 proof edits,
caught 12 adjacent program holes and verified the repair. The [Lake project](evidence/v1.9-layout.json)
retained its three links and failed only on the data change in both modes.

The [library snapshots](evidence/v1.9-library-revisions.json) covered 1,752
files from Lean CLI, quote4, ProofWidgets and Verso. All 11,783 SARIF
locations matched. Reversing input order and changing the hash seed
preserved all 30 reports byte for byte. The Verso graphs retained 1,134
and 1,227 links. Some findings acquired a different identifier because the
declaration's fully qualified name changed. Recheck the baseline before
interpreting an upgrade as a change in the program.

The [capacity study](evidence/v1.9-capacity.json) repeated the 20,000-file,
10,000-link project, 350,000-token table and 128 MiB collection. The
20,000 proof edits preserved all six scores. One new data hole lowered
the overall score from 99 to 69 and failed the comparison. Repair restored
99. A file, token or byte beyond each limit stopped the scan with exit 2
and left the requested new destination absent.

## v1.10 saved reports

The reader in `0999ade` lets someone with only a JSON report review it without
repeating the assessment. See [how to open a report](saved-reports.md) and
[the measured results](evidence/v1.10-reader.json). All measurements used
local files on 2026-12-23. Earlier releases here are local builds.

### Compatibility and limits

Python's JSON Schema validator checked ten exports against each of the ten
earlier schemas and the current one. All 110 combinations and 14 additional
examples passed. A separate run of the packaged reader accepted all 2,304
complete reports in the earlier test archive. It rejected one incomplete
preview that lacked embedded proof ranges. The set contains repeats and
synthetic tests. It is not a sample of independent users.

An isolated wheel served the workbench from an empty directory with an
empty executable search path. Lean and Lake were unavailable. After
loading the page, Chromium operated offline. At both 320 and 1,366 pixels
the viewer opened every historical example, two comparisons, one trusted
compiler result and two large CLI assessments.

| Original JSON | Size in bytes | Files | Findings | Matching downloads |
| --- | ---: | ---: | ---: | ---: |
| Lean source modules | 46,806,133 | 2,701 | 32,693 | 2/2 |
| Generated project | 34,332,552 | 20,000 | 1,000 | 2/2 |
| Whitespace-padded comparison | 67,108,864 | 2 | 8 | 2/2 |

All 30 ordinary opens and both padded files re-exported the exact bytes.
Two files one byte over the limit, two malformed files and two files
exceeding the structure limit were rejected. An existing editor and its
filter remained available. A repaired working copy with a resolved finding
and one excluded theorem also made the round trip from the browser.

The 16 states audited with axe-core 4.14.1 had no reported violations or
page-width overflow. Computed contrast checks for the two score labels,
decision, notice and badge ranged from 5.01 to 14.03. At both widths the
navigation arrows exposed the names **Previous page** and **Next page**.
Enter moved between 1–12 and 13–24. These checks address the incomplete
automatic tests. They do not establish universal accessibility. Chromium
policy blocked direct local HTML navigation. The independent offline HTML
check loaded the same downloaded content in a fresh document, preserving
the report's own script policy.

### Independent review

Reviewers found that the first reader accepted inconsistent file references,
a negative implied previous score and a reversed declaration. It also
offered **Review paths** for an unmatched directory absent from the saved
policy, with no corresponding panel. Such reports could replace an active
review. The corrected version rejected all twelve cases in the code review.
The security reviewer repeated each of three discrepancies in both a
working and a saved assessment. Every rejection kept the current data
and filter. Both reviewers cleared the revision, including ordinary cycles,
member removal, compiler results and earlier schemas.

A [generated score check](evidence/v1.10-weights.json) used 384 real engine
reports with varied weights, thresholds and findings. The inputs included
288 comparisons, 12 unscored results and 23 half-integer weighted means.
The reader accepted all 384. Changing one of the overall score, a penalty
or the gate decision caused all 384 altered copies to be rejected.
The test command `python3 -m unittest -v tools.browser_saved` includes both
rounding directions, a gate failure at 100, clean and broken cycle membership,
earlier shapes, read errors and cancellation. The reader checks internal
arithmetic. It has no source with which to verify the evidence itself.

### Programming analysis

The [source comparison](evidence/v1.10-sources.json) used the installed
`8c6dceb` candidate. The later corrections changed the viewer and web
packaging. The analysis pipeline was unchanged. Every value except the
tool version matched v1.9 in the 2,701-file project. All 11,973 header
positions and 7,077 direct links matched. Replaying the four individual
source trees yielded the same counts and rule results on 9,391 readable
files, including 9,246 in the three main references. Both modes covered
all 19 upstream multiline proof ranges. Comparison with Lean found no
disagreements in the 86,277 selected library positions, 2,334 positions
in 36 individual modules and 15,658 positions in 68 modules analyzed
in context. These sets overlap. See the v1.9 study for selection limits
and the remaining uncertainties in source-only assessment.

## v1.11 printed selections

Five durable Chromium tests cover the active editor, a saved comparison,
the standalone document, a long list and a deeply nested directory.
Run `python3 -m unittest -v tools.browser_print` with the test prerequisites.
These tests inspect print media, the selection, editor contents, local
exports and a real PDF response.

For the [installed study](evidence/v1.11-print.json), send each A4 or
Letter document through Chromium, extract its text with Poppler, check
the selection and render pages for visual inspection. The operating
comparison came from [round 14](evidence/v1.10-handoff.json). In a second
group, use a Greek and Japanese file label, 103 programming declarations,
one proof and an unsaved editor note. The last group uses legal, deeply
nested paths in an actual directory. Only our original generated examples
were used for the compiler cases in this study.

| Candidate `0cb05a0` | Documents | Pages | Evidence |
| --- | ---: | ---: | --- |
| Reopened v1.10 assessments | 20 | 33 | Ranges, selected errors, filters, decisions and exclusions |
| Workbench and exported HTML | 22 | 62 | 100 visible declaration summaries, expanded detail and private drafts |
| Nested directory reports | 18 | 51 | 54 complete path occurrences across three views |

At 320, 800 and 1366 pixels the saved viewer re-exported all nine JSON
files byte for byte without requests. The workbench and standalone HTML
retained four matching JSON results and the workbench preserved two original
sources. No query or private proof marker was printed. An active editor
kept its draft. Using the print command preserved the selected entry.
These tests disable browser-provided headers. A user can enable them in
the system dialog, where they can include a URL or local path.

Axe 4.14.1 found no automated violations across 20 screen views. The
remaining contrast checks measured 14.03 and 9.05 against the score
background. The two pagination controls exposed the names **Previous
page** and **Next page**. These checks cover Chromium and the recorded
fixtures. They do not certify every platform, printer or assistive device.

A reviewer found a header-only first sheet at 2,073 path characters.
On very long rows the score could also interrupt a copied path. The
revised print layout lets titles flow and moves the labels below long
paths. For 869, 2,073 and 3,793 characters the first page showed the
path and all 54 expected occurrences matched after removing page numbers
and wrapping whitespace. The Lean analysis and scoring code is unchanged
from v1.10.

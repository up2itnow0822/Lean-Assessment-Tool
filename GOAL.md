<!-- ue:goal v1 -->
# Goal: Assess the quality of Lean programs without grading proofs

**Status:** active
**Phase:** build
**Current version:** v1.21
**Empty review rounds:** 0
**Next review:** none
**Schedule reviews:** no
**Set:** 2026-12-23

## Objective

> Create a comprehensive Lean programming language assessment tool, end-to-end.

> This tool must focus on the coding aspects of Lean, not the proofs users enter. The assessment tool must judge code on: correctness, conciseness, formatting, security, clarity, and cohesion. This will be the preeminent Lean assessment instrument in the market.

Give a programmer reproducible findings, a location and a concrete way to improve each issue.
Keep score inputs, evidence limits and excluded proof regions inspectable. Verify the combination
against competing approaches, real programs, mixed proof/code libraries and user journeys.

## Market map

- [Lean and Lake](https://github.com/leanprover/lean4/tree/v4.38.0-rc2/src/Lean/Linter)
  supply typed diagnostics, lint records and a code-quality report. Lean also knows whether
  an elaborated declaration is a proof. Reuse the compiler for trusted input.
- [lean-fmt](https://github.com/jcreinhold/lean-fmt) covers style, imports and Unicode.
  [lean-cyclo](https://github.com/alok/lean-cyclo) measures branch complexity.
  [lean-metrics](https://github.com/AxiomMath/lean-metrics) analyzes built project dependencies.
  [Jixia](https://github.com/frenzymath/jixia) provides semantic extraction.
  [cLEANsheet](https://github.com/ANRGUSC/cLEANsheet) brings evidence to proof auditing.
- The surveyed workflows leave room for six specifically programming-oriented scores that
  also work before a Lake build, distinguish compiler evidence, show proof exclusions, track
  regressions and explain concrete repairs offline. No market-wide exclusivity is assumed.
- CSLib mixes executable definitions with thousands of theorems. Lean's own
  [proof folding fixture](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/tests/server_interactive/foldingRangeProofs.lean)
  distinguishes data from proofs even under identical syntax. This is the case for testing
  invariance under proof-only edits and reporting uncertainty when semantics are unavailable.

## Assumptions

- Develop [Lean Assessment Tool](https://github.com/up2itnow0822/Lean-Assessment-Tool)
  in the public repository created by the owner. Keep the `lean-code-assesser` package
  and `lean-assess` executable compatible. License the project under Apache-2.0.
  Keep assessments local. Do not buy services, use billable runners, publish packages
  or transmit user programs.
- Target Lean 4.38.0-rc2. Python 3.11+ provides a portable offline CLI and local browser app.
  Explicitly trusted elaboration may execute code. Default operation must never do so.
- Treat quality scores as review signals. Compiler success cannot establish intent, runtime
  safety or total correctness. Style conventions and priorities are configurable.
- Operating evidence means running the installed product on genuine source and dedicated
  test cases in this environment. Record evidence gaps honestly. No scheduled automation.
- Use GitHub pull requests for changes to the protected default branch. Check every
  result and review comment on the exact proposed revision. Never bypass the rules.

## Versions

### v1.0 — Program assessment from source to decision (live: 2026-12-23, local)

All results below were checked on 2026-12-23 at `5643784`.

- [x] End-to-end (default) — the installed dispatch example produced a score of 91 across six dimensions with nine actionable findings and five matching report formats. See [scoring](docs/guide.md).
- [x] Proof boundary — regression pairs passed in both modes. The [corpus study](docs/verification.md) matched 19/19 upstream proof ranges and 598/598 selected typed declarations.
- [x] Turnkey (default) — installed the offline wheel. A fresh environment passed doctor, all CLI exits, a compiler check and a two-module Lake build. Local browser requests and offline exports worked.
- [x] Tested (default) — `tools/verify.sh` passed 69 automated cases and six Chromium journeys. Anvil quality, security, preflight (6/6) and committed-source smoke passed.
- [x] Used (default) — assessed 9,246 readable files from the three trees. Anvil recorded 10/10 acceptance checks covering all 12 requirements. The separate browser review led to fixes for invalid replacement and narrow displays.
- [x] Integration — local JSON and SARIF validation, comparison, exit-code and exact-revision merge policy tests passed. See the current repository requirements below.

### v1.1 — Repair and reassess with stable program scope (live: 2026-12-23, local)

Checked at `c839489` on 2026-12-23, with independent case reviews on the
revisions listed in [the verification record](docs/verification.md).

- [x] Predicate and help arguments — both modes kept the same five programs and excluded the same seven proofs in the twelve-declaration probe. Batteries lost exactly six false findings with zero additions. All 210 sample observations stayed stable.
- [x] Value and evidence arguments — the installed arguments journey retained data holes on lines 3, 5 and 7 only. Adjacent typed-getter and optional-return probes passed, including holes in data.
- [x] Local revisions — eight browser tests passed including exact selection, editing multiple files, cancelling and matching offline HTML and JSON exports. Additional narrow-screen testing found that the selected text can be horizontally offscreen, carried into review.
- [x] Changed file sets — a v1.0 baseline showed +3, one retained and one resolved for the same pair. Omitting Queue.lean changed the comparison to one out of scope, one resolved and no score delta.
- [x] Release audit — matched 37 package files, 78 automated tests, eight browser tests, 12/12 UAT checks across 15 requirements, 6/6 preflight checks and a clean-room compiler smoke run. Separate v1.0 rollback reproduced the original example JSON.

### v1.2 — See, assess and keep the corrected program (live: 2026-12-23, local)

Verified on 2026-12-23 at `36a6965`, including the [independent cases](docs/verification.md).

- [x] Visible locations — four touch reproductions and two long examples displayed the selected token correctly. Chromium checked offsets and exact replacements at 320 and 390 pixels.
- [x] Working copies — single-file and ZIP downloads matched the assessed UTF-8 text. Full report exports omitted marker text. Reserved-name, path and normalized-alias rejection tests passed.
- [x] Result types — matched 869 programs and 537 proofs against Lean. Both modes retained 15 data holes and excluded 22 proof placeholders across thirteen additional examples.
- [x] Release audit — 80 automated cases, nine browser journeys, 14/14 UAT checks covering 18 requirements, 6/6 preflight checks and clean-room compilation passed. Reinstalling the previous wheel in isolation reproduced its original output.

### v1.3 — Explain direct literal mismatches before a build (live: 2026-12-23, local)

Verified at `96780b5` on 2026-12-23. See [study details](docs/verification.md).

- [x] Source review — all five booking mistakes were found. The repaired program scored 100 in both modes. The implicit Option conversion was accepted.
- [x] Compiler comparison — in 209 cases the scanner warned on all 141 rejected declarations, once each, and on none of the 68 accepted cases. The replay exercised scoped instances, local aliases, typed and inferred defaults and coercion direction.
- [x] Proof boundary and evidence — trusted review matched 67 error positions with no duplicate literal warnings. The paired edits preserved scores and findings. The privacy recheck covered 77 masked excerpts. Reviewed the four new findings in 9,246 upstream files and compared 145 additional textbook files.
- [x] Release audit — 38 installed assets matched. All 94 automated tests, 10 Chromium journeys, 15 UAT checks covering 19 requirements, six preflight checks and a clean compiler smoke passed. The previous version reinstalled in isolation and reproduced its saved report.

### v1.4 — Keep targeted scans anchored to the repository (live: 2026-12-23, local)

Verified at `e848077` on 2026-12-23. The [project study](docs/verification.md)
was repeated after correcting the empty-root case. All results matched.

- [x] Locations — all 100 SARIF locations and fingerprints matched the intended source across 18 bundles in both modes. All 90 files omitted the machine path. Independent review checked 196 more locations.
- [x] Regression gates — each unchanged queue retained ten findings with zero additions or resolutions, no score delta and no sibling scan. Both modes flagged ten additions and failed the warning gate on a real regression. Each repair resolved ten.
- [x] Input boundary — tested outside, missing, file, empty and symlink roots, malformed inputs, stdin, anchored exclusions, punctuation, non-ASCII names and repeated inputs. Both modes found all six quoted and plain local import edges. Independent review confirmed the last empty root fix and its positive control.
- [x] Release audit — 38 package files matched. All 104 tests, ten browser journeys, 16 acceptance checks across 20 requirements, six preflight checks and clean-room compilation passed. An isolated rollback reproduced the previous JSON. Ten offline exports matched on Python 3.11, 3.12 and 3.13.

### v1.5 — Put gate failures and findings next to the score (live: 2026-12-23, local)

Verified on 2026-12-23 at `c5ae44f`. The [decision and browser study](docs/verification.md)
was repeated with the installed wheel. Results matched the previous candidate.

- [x] Decision clarity — all six display cases passed. Failed gates took priority at 100, 86 and N/A. Independently compared 47 cases against v1.4. All exit decisions, scores and 79 finding identities matched.
- [x] Changes — the single new warning failed at an unchanged 100. The advisory result showed one warning. Its repair cleared the gate, still at 100. The New badge remained visible at 320 pixels.
- [x] Accessible labels — all six score buttons exposed the visible label and score in order and retained keyboard focus. Zero automated violations across 14 tested views. Follow-up checks covered contrast and pagination. Filter combinations survived desktop keyboard and mobile touch activation.
- [x] Release audit — 106 automated tests, 16 Chromium journeys, 17 acceptance checks covering 22 requirements, all six preflight checks, clean-room smoke, prior wheel rollback and the 100-file round trips passed. Ten offline report files matched across three Python versions.

### v1.6 — Separate markup and custom syntax from program errors (live: 2026-12-23, local)

The [markup study](docs/verification.md#v16-markup-and-local-grammar) records
the first four checks at `ecb63cb`. Both engines found only the real hole
on the card. All 28 punctuation and atom combinations preserved program
results after the proofs changed. All 11,613 library findings matched source
coordinates. The compiler sample matched 1,406 of 1,406 positions.

- [x] HTML literals — reproduce five spurious observations on a compiler-accepted card. Remove them and retain the genuine unfinished value. Verify content, attributes, comments, nesting, spread and interpolated strings.
- [x] Data and proof boundaries — preserve program evidence and precise locations in interpolations, exclude their proofs, and avoid emitting raw markup in excerpts. Test malformed input and depth limits.
- [x] Quoted grammar — recover definitions and theorems following the custom macro quotation. Respect successful compilation of the unusual delimiters in trusted review and retain real syntax errors.
- [x] Library checks — repeat the revision study and original source corpus. Investigate any change in program coverage, exclusions or errors. Verify report determinism and the 1,406-position compiler comparison.
- [x] Release audit — verified `b66a17d` with 120 tests, 17 browser journeys, 18 acceptance checks covering 24 requirements, six preflight checks, quality and security scans, a clean-room build and an isolated rollback. All ten example exports matched across Python 3.11, 3.12 and 3.13.

### v1.7 — Resolve imports across library source directories (live: 2026-12-23, local)

The [v1.7 study](docs/verification.md#v17-library-directories-and-proof-names)
at `764f72e` covered four matched Lake projects, 2,361 local links, 11,617
SARIF locations and 30 identical replayed reports. Direct comparison with
Lean matched all 1,406 test positions. Independent retests covered the
boundary, name resolution and navigation findings.

- [x] Project layouts — reproduce the imported proof regression with a two-library Lake package. With explicit source directories, both engines must resolve the three links, exclude both proofs and identify only the real program hole.
- [x] Configuration and scope — support CLI and TOML roots, stable labels, collision detection, quoted module names, subset scans and policy-safe baselines. Preserve the old default and keep project scripts inert.
- [x] Explain incomplete information — surface candidate directories, unmatched settings and ambiguous names in review reports. No guessed match may change scores. Test the offline HTML with the command-line results.
- [x] Real projects — compare both Verso revisions with an independent path lookup. Account for every edge and any change in exclusions. Repeat compiler and proof invariance checks.
- [x] Release audit — verified `e790cc8` with 138 automated tests, 22 browser journeys, 19 Anvil checks covering 26 requirements, all six preflight checks, quality and security review, a fresh installation, the prior-release rollback and ten matching exports across Python 3.11, 3.12 and 3.13.

### v1.8 — Keep proof exercises out of coursework assessments (live: 2026-12-23, local)

At `d265dc5` the [course review](docs/evidence/v1.8-lab.json) excluded all
23 selected examples. The original, single edit, reversion and full rewrite
kept the score at 68 and retained all 618 findings. Independent comparisons
with Lean verified 54 data holes, 69 proofs and unchanged scores across 27
pairs per mode. Scope checks passed for all 146 independent assertions.

- [x] Reproduce and correct the gate failure across 17 course files. All 23 reviewed examples must land within proof regions. Replacing those proof bodies must preserve the six scores and every finding identity.
- [x] Recognize visible Boolean coercions in type position, including an explicitly specialized result, and separate assignments inside result-type `let` expressions from implementation bodies. Keep real data holes visible.
- [x] Recognize direct local notation for known predicate heads, including the typing judgment, infix and congruence exercises. Avoid treating arbitrary punctuation, overloaded notation or unrelated data constructors as proofs.
- [x] Comparison — [v1.8 evidence](docs/verification-continued.md) at `dc58fe7` covers 2,334 typed positions, 9,391 individual source files, 1,752 library files and 108 proof rewrites. All 11,609 SARIF locations matched. All 30 repeated reports were byte-identical.
- [x] Release audit — verified `b0b9bcc` with 175 automated tests, 23 browser journeys, 21 Anvil checks covering 28 requirements, all six preflight checks, quality and security review, a fresh installation, the prior-release rollback and ten matching exports across Python 3.11, 3.12 and 3.13.

### v1.9 — Use exactly the declared imports (live: 2026-12-23, local)

- [x] Matched all 11,973 [explicit import positions](docs/evidence/v1.9-headers.json) across 2,701 modules and all 7,077 direct program edges. The independent cases matched 95 of 95 lists, including quoted and repeated imports.
- [x] Both modes passed the proof case, failed the data case and avoided the false duplicate and cycle. All ten exports and the browser test for the three-file edit passed.
- [x] Independent review of `a3f6a44` verified visibility in signatures, defaults, bodies and re-exports. Source and trusted modes agreed on 12 data positions. All 70 export checks kept the selected proof markers out.
- [x] The [v1.9 studies](docs/verification-continued.md#v19-imports-and-visible-names) matched 86,277 library positions, 15,658 project positions and 2,334 individual positions. Replayed the 9,391 source files, 1,752 library files and 20,000 proof edits. A new data error failed and its repair restored the score.
- [x] [Release audit](docs/evidence/v1.9-release.json) at `cd19487` passed 231 automated tests, 24 browser journeys, 23 Anvil acceptance checks spanning 30 requirements and all six local release checks. Confirmed clean installation, restoration of v1.8, a successful upgrade and all five formats on three Python versions.

### v1.10 — Read a saved review without the sources (live: 2026-12-23, local)

- [x] At `0999ade`, reopened saved CLI comparisons, compiler results and proof-only assessments, including all ten previous releases. An isolated installation with no Lean, Lake or source project served the app. The viewer worked offline.
- [x] Both reviewers confirmed score, location, filter and export behavior. The [score study](docs/evidence/v1.10-weights.json) accepted 384 results with varied weights and rejected 384 inconsistent copies. Saved views offered no editor or working copy.
- [x] All twelve independent rejection cases kept the editor, original source, assessment and search text. Both widths accepted exactly 64 MiB, rejected one byte more and retained the active review on invalid input or cancellation.
- [x] The [viewer study](docs/evidence/v1.10-reader.json) verified 30 identical downloads at two widths and 16 accessibility checks. Both independent reviewers cleared `0999ade`. The [source study](docs/verification-continued.md#v110-saved-reports) confirmed the earlier assessment results.
- [x] [Release audit](docs/evidence/v1.10-release.json) at `34f582b` passed 232 automated tests, 32 browser journeys, 24 Anvil acceptance checks for 32 requirements and six local release gates. Rollback, upgrade and all 15 report comparisons succeeded across Python 3.11–3.13.

### v1.11 — Print the part of the assessment under review (live: 2026-12-23, local)

- [x] Reopened the 130-file comparison at `0cb05a0`. The printed view correctly identified rows 13–18 of 18 matching observations, 146 total, a single file with four filters and a search with no matches. Scores, decision and version remained visible.
- [x] Checked the limit of 100 files, 100 declaration summaries, expanded proof exclusions, active searches and an unsaved draft. Both paper sizes excluded the private markers, controls and queries.
- [x] The [print study](docs/verification-continued.md#v111-printed-selections) verified 60 documents covering 146 pages, 54 complete paths and 20 accessibility checks. Nine original saved exports, four JSON results and two working copies matched. No network requests occurred during the offline exercises.
- [x] [Release audit](docs/evidence/v1.11-release.json) at `b1209f6` passed both independent reviews of the identical code at `0cb05a0`, all 232 automated cases, 37 Chromium journeys, 25 Anvil acceptance checks spanning 34 requirements and six local release gates. Verified clean installation, rollback, upgrade and 15 cross-version report comparisons.

### v1.12 — Check parameter use in the program Lean elaborated (live: 2026-12-23, local)

- [x] [Parameter evidence](docs/evidence/v1.12-parameters.json) at `7d0aeec` covers 16 execution results in the 12-declaration exercise, 41 values per proof variant and all 45 independent checks. All 704 labelled positions matched in a generated 1,409-parameter file.
- [x] [Independent reviews](docs/verification-parameters.md) confirmed induction, equality, closures, field defaults, strict diagnostics, shadowing and adjacent completed functions. The two unused neighbors, three data holes and two compiler errors in the recovery example were preserved. Editing proofs left the findings unchanged.
- [x] [Application checks](docs/evidence/v1.12-application.json) verified seven source and trusted pairs, 70 reports and 104 browser details. [Compiler studies](docs/evidence/v1.12-compiler.json) matched all 86,277 selected library positions, 11,973 imports, 7,077 links and the earlier results on 9,391 individual source files.
- [x] The [local release audit](docs/evidence/v1.12-release.json) passed 249 automated tests, 37 Chromium journeys, 26 acceptance checks across all 36 requirements and all six preflight checks. Reproduced all five formats on Python 3.11, 3.12 and 3.13, rolled back to v1.11 and upgraded.

### v1.13 — Report executable program checks where Lean found the failure (live: 2026-12-24, local)

- [x] All [655 answers](docs/evidence/v1.13-assertions.json) at `bc4e44c` matched the independent key and Lean. The regression produced exactly 21 new errors, the proof edit retained all 21 and the repair resolved all 21.
- [x] [Scope checks](docs/evidence/v1.13-scope.json) covered five upstream examples, all 1,881 checks located by the Init parser in 1,696 accepted files and 86,277 declaration positions. Standalone, adjacent and multiline checks retained the intended scope and excluded consumed diagnostics.
- [x] [Application evidence](docs/evidence/v1.13-application.json) covers 51 bundles, 255 exports, compiler and source results, a Lake project, Unicode positions, offline inspection and saved reports. Checked both sides of the source capacity limits and 121 reported failures among 2,048 trusted assertions.
- [x] The [recursive helper study](docs/evidence/v1.13-recursion.json) identified the check left unconfirmed by Lean. Direct evaluation returned false. Moving the helper exposed the failure and correcting the expected answer cleared it. The notice itself carried no penalty.
- [x] The [callback study](docs/evidence/v1.13-callbacks.json) covered all 30 proof and value signatures and 9,017 program locations in the 17 boundary groups. [Separate reviews](docs/evidence/v1.13-reviews.json) confirmed the fixes, including suppressed warnings and proof-only comparisons.
- [x] [Release audit](docs/evidence/v1.13-release.json) passed 323 automated tests, 42 browser tests, 38 acceptance checks across 40 requirements and six preflight checks. Verified the clean install, five formats on three Python versions, rollback and upgrade.

### v1.14 — Keep program inputs, delayed values and grade thresholds precise (live: 2026-12-24, local)

- [x] Lean accepted the 24 [warehouse answers](docs/verification-inputs.md#warehouse-operations). The 40 reviews covered four layouts. Each faulty version triggered six errors and each repair cleared them with proofs unfinished.
- [x] [Both modes](docs/evidence/v1.14-inputs.json) kept all 752 data locations and excluded all 392 proof arguments across 300 calls. Lean checked 32 examples using 16 library operations. Both modes found all 34 missing values and charged no proof argument.
- [x] Checked [144 definitions](docs/verification-inputs.md#arguments-and-delayed-goals) and 196 values in all field orders up to three. Both modes matched the exact data coordinates. The [mixed controls](docs/evidence/v1.14-cross-checks.json) retained cleanup work through proof edits.
- [x] [Library comparison](docs/evidence/v1.14-library.json) preserved 123 cleanup actions in 109 selected files. Trusted review excluded all 20 deferred proof clauses. Source review excluded 16. The four remaining clauses and the limits of synthetic input tests are documented.
- [x] All 30 [threshold cases](docs/verification-inputs.md#arithmetic-and-prior-reports) matched independent arithmetic in both modes, with 2,418 weighted scores and 154 gates independently checked. The offline viewer preserved 64 prior and current reports on each of two widths.
- [x] [Independent reviews](docs/evidence/v1.14-reviews.json) cleared the exact revision. The [local release](docs/evidence/v1.14-release.json) passed 374 automated and 43 browser tests, 47 acceptance checks across all 45 requirements and six preflight checks. Verified the clean install, three Python versions, rollback and upgrade.

### v1.15 — Follow library imports and identify the referenced code (live: 2026-12-24, local)

- [x] [Two import layouts](docs/verification-references.md#membership-and-bounds) preserved all 45 reviewed reads and 27 deliberately missing values each. All 14 other imported calls and eight data controls also passed in both modes. Proof edits preserved the scores and finding identities. Repairs cleared the data errors.
- [x] [Library verification](docs/evidence/v1.15-library.json) matched the generated Lean metadata and all 86,277 comparable declaration locations. Compared 2,701 files together and 9,391 separately. Confirmed all 340 changed embedded ranges in the standalone Init and Std files.
- [x] The [operation controls](docs/evidence/v1.15-names.json) kept 78 numeric answers clear of the target warnings. Checked local functions, pattern names, shadowed fields and earlier defaults.
- [x] Both modes found exactly 60 inert references among 84 definitions and all 14 selected sites from nine real files. Compared locations in JSON, HTML and SARIF and checked all 180 exercise exports.
- [x] [Independent reviews](docs/evidence/v1.15-reviews.json) cleared the exact build after ten corrections. [Local verification](docs/evidence/v1.15-release.json) passed 411 automated and 43 browser tests, 49 acceptance checks covering all 48 requirements and six preflight checks. Verified the clean install, upgrade, rollback and 106 views of historical and new reports.

### v1.16 — Give accurate simplification advice at the right expression (live: 2026-12-24, local)

- [x] All ten [classroom reports](docs/evidence/v1.16-campus.json) matched the expected scores and locations. Both faulty programs failed exactly 64 price checks each at the threshold. The other 1,152 checks passed. The verification note records the declaration label difference.
- [x] All six [editor selections](docs/verification-branches.md#following-the-suggested-change) landed on `if`. Verified excerpts, SARIF and stable identifiers. Four moved findings in the combined library retained their identities.
- [x] Source and trusted review found the expected 25 simplifications. Lean confirmed all 46 answers after the edits. Checked local names, qualified constructors, dependent cases and state updates.
- [x] Replaced 477 lambda arrows in memory across 145 files. All scores and counts agreed. Checked the original excerpts and proof positions in both modes on trusted examples.
- [x] Both modes found all [119 missing values](docs/evidence/v1.16-branches.json) through proof edits. All cleared after repairs. Lean then accepted 177 assertions. Checked 390 exports across the exercises.
- [x] Reviewed all 41 changed results among [9,391 individual files](docs/evidence/v1.16-library.json). Combined review agreed with all 86,277 selected compiler locations, 11,973 explicit imports and 7,077 program links.
- [x] [Independent reviews](docs/evidence/v1.16-reviews.json) cleared the installed revision. [Verification](docs/evidence/v1.16-release.json) passed 429 automated tests, 44 browser tests, all 54 acceptance checks covering all 52 requirements and six preflight checks. Verified rollback, upgrade and 252 offline report views.

### v1.17 — Keep project paths through review and repair (live: 2026-12-24, local)

Verified `95723fd`. See the [folder review study](docs/verification-folders.md).

- [x] The CLI and browser agreed on 49 paths, 32 program links, scores, exclusions and findings in [three public projects](docs/evidence/v1.17-projects.json). ParseIt kept all three files named `Basic.lean`.
- [x] Confirmed preview before submission, filtering before reading, no requests during selection, cancellation, delayed reads, empty files, oversized inputs, unsupported browsers and recovery of pasted or edited drafts after invalid selections.
- [x] Checked 66 project submissions in Chromium, Firefox and WebKit. Verified the selected value, comparison and exact archived sources including nested paths. Twenty-four further checks preserved empty modules and excluded 113 proofs.
- [x] Rejected unsafe and ambiguous ZIP names. Checked Greek aliases, character support, mixed line endings, flat inputs and one nested file. Reopened 146 distinct reports twice and [re-exported all 292 byte for byte](docs/evidence/v1.17-browsers.json).
- [x] Both [independent reviewers](docs/evidence/v1.17-reviews.json) cleared the installed revision. [Verification](docs/evidence/v1.17-release.json) passed 438 automated tests, 52 browser tests, all 57 acceptance checks for all 55 requirements and six preflight checks. Rollback and reinstall passed.

### v1.18 — Distinguish nested judgments from program types (live: 2026-12-24, local)

Verified `74c3453`. See the [notation study](docs/verification-notation.md).

- [x] All 97 course markers matched the labels. Only ten program holes were reported. The six anonymous examples were excluded and the proof edits preserved 606 findings. Replacing the ten values cleared the fresh error gate. Ten browser submissions matched the CLI.
- [x] Checked 1,412 accepted expressions in source mode. Both modes matched the independent 24 labels and the positions and gates in 75 more programs. The browser tutorial went from 69 to 100 and stayed at 100 on a proof edit.
- [x] Reviewed scope, shared spellings, incomplete expressions, precedence and conservative limits. Inspected all six files that changed among 9,246 individual scans. Matched 86,277 comparable compiler declarations in the combined library review.
- [x] Verified package contents, Python 3.11–3.13, rollback, upgrade and 550 offline opens of 275 distinct reports. Both reviewers cleared this revision. Passed 459 unit and integration tests, 52 browser tests, all 59 acceptance checks covering 57 requirements and six preflight checks.

### v1.19 — Follow possible moves and explain the active policy (live: 2026-12-24, local and GitHub)

Verified `b8e952b`, merged as `5a50dbe`. See [the refactor study](docs/verification-refactors.md).

- [x] All 60 warning locations and 13 possible links matched in both directions on 28 pairs. Sixteen negative pairs stayed clear.
- [x] Checked 670 pairs against raw declarations in seven refactors, 4,940 SARIF results and a separate two-module Lake project. Moves remained new and proof edits retained identity.
- [x] Across three projects all 1,085 score checks matched, including ties, caps and unscored inputs. Checked all five exports and 72 offline policy views.
- [x] Reopened 379 reports at two widths. Checked all 623 links in the largest list across four views and exercised keyboard focus, editing, print and invalid inputs.
- [x] Preserved the existing assessment across 9,246 readable inputs. Verified packaging, upgrades, rollback, both independent reviews, 538 automated tests, 62 acceptance checks and both registered GitHub checks.

### v1.20 — Keep Verso documents separate from the surrounding program (live: 2026-12-24, local and GitHub)

[Document and binding study](docs/verification-documents.md) · [Release evidence](docs/evidence/v1.20-release.json)

- [x] Preserved all 567 marked starts in 332 files without scoring prose. Original, blank and stress variants produced the same program evidence.
- [x] Recovered all 30 program holes and 30 checks while excluding 18 proofs on the initial compiler controls. Located all 193 labelled program holes across the broader 238-file comparison in each mode.
- [x] Verified quotation, draft and local binding boundaries. Reopened 455 reports at two widths, compared the five exports and completed the Arrival repair by keyboard.
- [x] Rechecked 9,246 readable files, Python 3.11–3.13, rollback and independent reviews. Passed 606 automated tests, 65 acceptance checks and both GitHub checks. Verified the protected branch after merging.

### v1.21 — Trace program decisions from a report to the code

- [ ] Reach every declaration, including later entries in all 100 large files. Search by name and file, distinguish visibility and trace unique local uses in both directions. Do not infer uses from proofs or choose among ambiguous names.
- [ ] Expose every path in scope and both directions of the 90/91-file CSLib comparison. Verify keyboard, narrow layouts, accessible labels, print, editable and read-only views. Preserve saved JSON bytes.
- [ ] Locate 80 inverted Boolean conditions and 72 repeated calculations in both modes. Keep 152 proof cases, shadowed names, longer expressions, observable tests and repairs free of those suggestions.
- [ ] Locate 32 spacing outliers in 288 layout cases. Protect the 104 proofs, comments, ordinary formatting and all 216 executable checks. Demonstrate per-rule opt-out.
- [ ] Retain 59 program examples and exclude 449 proofs in CSLib as separate files and as a project. Ignore 38 comment mentions. Locate all 48 missing program values and exclude the 48 matching proof markers in eight independently labeled Lean projects, with both readers.
- [ ] Reassess 30 independent assignments, all six dimensions, 13 explicit requirements on review copies and the 9,246 source files. Verify CLI, web, exports, compatibility, installation, rollback, specialist reviews and protected GitHub checks.

## Review log

- 2026-12-23 — [Round 1](docs/rounds.md) found false proof findings, missed data
  holes, an editing dead end and a misleading score improvement on missing files.
  The VS Code, lean-fmt and lean-metrics review supported a focused revision
  workflow. Accepted all five v1.1 criteria. Reset the empty count to zero.

- 2026-12-23 — [Round 2](docs/rounds.md) reproduced four invisible selections,
  a missing save path for edits and four missed GetElem implementations among
  808 additional typed positions. Lean Web, CodeMirror and the standard library
  informed v1.2. Anvil had no open feedback. Reset the empty count to zero.

- 2026-12-23 — [Round 3](docs/rounds.md) exposed a perfect source score for
  five compiler-rejected literal values. Accepted a conservative warning scoped
  to explicit primitive types. The Anvil feedback list was empty. Reset the count.

- 2026-12-23 — [Round 4](docs/rounds.md) reproduced a false gate failure and
  zero resolvable SARIF locations on targeted scans. Accepted an explicit
  project root for all formats and baselines. The feedback list was empty.
  Reset the empty count to zero.

- 2026-12-23 — [Round 5](docs/rounds.md) held 194 findings and every score
  stable across 108 proof edits. Each engine caught the 12 data controls
  and their repairs. Fresh market and feedback checks supported no new work.
  Empty round 1.

- 2026-12-23 — [Round 6](docs/rounds.md) reproduced two positive ratings on
  failed gates, including a score of 100, and six control label discrepancies.
  The two 100-file browser round trips passed. Accepted the decision and
  accessibility changes. Reset the empty count.

- 2026-12-23 — [Round 7](docs/rounds.md) located a false program error
  in real HTML syntax after comparing 1,752 file assessments. Confirmed the
  problem with Lean and reproduced a lost declaration after a quotation.
  Accepted the v1.6 boundary and verification work. Reset the empty count.

- 2026-12-23 — [Round 8](docs/rounds.md) reproduced a 31-point loss after
  editing only an imported proof. Both modes missed three direct links.
  Adopt explicit library source directories and report uncertain layout
  information. Reset the count.

- 2026-12-23 — [Round 9](docs/rounds.md) reproduced a false regression
  on a proof-only edit in a public teaching lab. Reworking 23 proofs
  changed the score and 15 findings. Opened v1.8 and reset the count.

- 2026-12-23 — [Round 10](docs/reviews.md) checked 14 SARIF bundles in
  two independent tools. Every result matched across 188 locations.
  Both modes retained 20 findings through proof edits and caught the new
  program error. No actionable gap emerged. Empty round 1.

- 2026-12-23 — [Round 11](docs/reviews.md) passed the file, token and
  project-size checks. Seven extra import names on official source led to
  a false proof error and a hidden data hole in two compiled examples.
  Opened v1.9 and reset the count.

- 2026-12-23 — [Round 12](docs/reviews.md) found a gap in the offline
  handoff. A saved JSON comparison could not be reopened in the app.
  Opened v1.10 for a read-only viewer. Keep the source editor separate
  and the file in the browser. Reset the empty count.

- 2026-12-23 — [Round 13](docs/reviews.md) checked six programming
  interventions in both modes. All 12 proof-only comparisons preserved
  their scores. The 12 repairs affected only the intended dimension and
  cleared the gate. The market and feedback checks yielded no supported
  addition. Empty round 1.

- 2026-12-23 — [Round 14](docs/reviews.md) reopened nine assessments
  offline. The printed copy lost the active filters and page range and
  exposed a scope search term. Opened v1.11 and reset the count.

- 2026-12-23 — [Round 15](docs/reviews.md) found advice to remove
  parameters in unfinished code. Three parameters reported unused
  actually changed the program output. A local variable concealed an
  unused input. Opened v1.12 and reset the empty count.

- 2026-12-23 — [Round 16](docs/reviews.md#16--executable-program-checks--2026-12-23)
  found 21 failed Lean assertions in a trusted assessment with perfect
  correctness and a passing gate. Three other cases blamed the preceding
  function. Accepted the executable check work and reset the empty count.

- 2026-12-24 — [Round 17](docs/reviews.md#17--proof-arguments-delayed-goals-and-rounding--2026-12-24)
  reproduced grades for proof arguments in source mode, imprecise
  locations for mixed goals in compiler mode and seven failed score gates
  on exact ties. Opened v1.14 and reset the empty count.
- 2026-12-24 — [Round 18](docs/reviews.md#18--imported-arguments-and-name-resolution--2026-12-24)
  found proof arguments charged in both standard library import
  layouts. Both modes flagged benign local names and missed real
  references. Opened v1.15 and reset the empty count.

- 2026-12-24 — [Round 19](docs/reviews.md#19--classroom-review-and-simplification--2026-12-24)
  confirmed the grades and exposed advice that would change computed
  values. The editor highlighted the middle of the expression and two
  nested branches were missed. Opened v1.16 and reset the empty count.

- 2026-12-24 — [Round 20](docs/reviews.md#20--reviewing-a-project-in-the-browser--2026-12-24)
  found a different module graph after selecting the same files in
  the browser. A project with repeated names could not be opened.
  Opened v1.17 and reset the empty count.

- 2026-12-24 — [Round 21](docs/reviews.md#21--course-exercises-with-local-notation--2026-12-24)
  identified six proofs counted as code and two missed data holes in
  the accompanying control. Opened v1.18 and reset the empty count.

- 2026-12-24 — [Round 22](docs/reviews.md#22--following-refactors-and-reading-the-policy--2026-12-24)
  found an apparent resolution after a module split and hidden
  policy settings on reports. Opened v1.19 and reset the empty count.

- 2026-12-24 — [Round 23](docs/reviews.md#23--documents-inside-lean-programs--2026-12-24)
  found prose blocking an error gate and real unfinished values
  missed after a document. Opened v1.20 with zero empty rounds.

- 2026-12-24 — [Round 24](docs/reviews.md#24--reading-a-program-from-the-report--2026-12-24)
  identified 26,433 inaccessible declaration entries, two absent kinds
  of branch advice, extreme spacing and truncated path lists. Opened
  v1.21 with zero empty rounds.

## Blockers

- The owner supplied the public repository on 2026-12-24, resolving the earlier
  creation restriction. A merge requires a successful GitHub Actions `build` job,
  every other check green and all comments resolved on the reviewed head.

## Work log

[Earlier entries through v1.11](docs/history.md) record setup, releases and audits.

- 2026-12-23 — Four Lake builds, 15 execution results and 14 installed
  assessments exposed an unnecessary clarity penalty in an unfinished
  program. A 12-function check reproduced three incorrect reports of
  unused arguments and a shadowed binder. Recorded the comparison and
  opened v1.12 to use compiler evidence for data parameters.

- 2026-12-23 — Replaced name matching in CLR006 with compiler local
  identities and signature dependencies. The 21 targeted cases passed.
  Direct execution confirmed different contexts for stored defaults
  and automatic tactics. The 44-module study exposed native replacements
  and incomplete universe information for lifted helpers. Rechecked all
  1,539 parameters after handling these cases. A separate stress test
  found all 704 expected locations in 1,025 declarations. Added precise
  [review guidance](docs/parameter-review.md). Verify the installed
  candidate against the independent exercises and library studies.

- 2026-12-23 — Installed candidate `81990d4`. Verification against 2,701
  modules, 36 individual files and the 68-module selection matched all
  checked positions. Security review cleared the boundaries. Code review
  found a score change on proof matches, strict lint settings, a callback
  domain dependency and a missed shadowed parameter. Reproduced all four.
  Fixed the uses of generated arguments and the local identities in the
  signature. Added coverage for each case and a custom Lean term generating
  placeholders in data, defaults and proofs. Keep the release on hold for
  another independent review and fresh checks.

- 2026-12-23 — Both reviewers confirmed the fixes at `8e5adf5`. They
  reproduced two further cases. An induction on a proof changed an
  otherwise identical score from 99 to 100. A generated placeholder in
  an unused structure's data default did not produce a finding. Inspected
  Lean's recursors and separate field definitions. The revised bridge
  returns 99 for both induction variants and reports the unconstructed
  structure's default at its declaration, with no finding on the proof
  field. Added regression cases and kept the release on hold for review.

- 2026-12-23 — Both specialists cleared `157a1f9`. The full suite then
  exposed one older expectation that treated a source review and an
  expanded default identically. Lean's `#print` confirmed `count := sorry`
  in the caller that omitted the field. Supplying 4 removed the extra
  finding. Editing just the proof had no effect. Kept this evidence for
  regressions introduced at a call site, clarified the advice and added
  a test that checks Lean's own expansion. Recheck the complete suite.

- 2026-12-23 — Verified and installed `7d0aeec` as v1.12. Both
  specialists cleared the final change. The 109-commit bundle cloned
  cleanly and reproduced the same wheel offline. The release evidence is
  pinned to that commit. The GitHub integration still lacks repository
  administration access. Review the installed version on new workloads.

[The v1.13 work log](docs/assertion-development.md) records the
intermediate candidates, the review findings and the regression studies.

- 2026-12-24 — Installed `bc4e44c` as v1.13 locally. Replayed the
  [full verification](docs/verification-assertions.md) against the
  reviewed wheel and recorded the exact compiler, source and browser
  evidence. Both independent reviewers cleared the revision. Returned
  to operating with an empty count of zero.

- 2026-12-24 — Compared installed v1.13 with Lean on inventory updates,
  delayed values and exact thresholds. Recorded the results before
  implementation. Split the work into source signatures, goal selection
  in each mode and exact scoring with saved-report compatibility.

- 2026-12-24 — Checked the new signature table against Lean's Init
  types. Compared 23,948 library declarations with their visible
  signatures. Found 845 of 868 explicit proof positions with zero
  data positions marked as proof. Lean confirmed the proof type at
  each of 30 removed error locations and 25 reclassified declarations.
  Added regression checks for data supplied after a local binding.
  The candidate still needs release review and installed verification.

- 2026-12-24 — Held the first candidate `6544228`. The security check
  passed. The quality check reported a type-only dependency cycle
  and complex control flow. Introduced a small interface for the
  binder reader and separated registration, grouping and test generation.
  The revised worktree passed the full quality and security gates.

- 2026-12-24 — Held `9e0866c` after two independent reviews. Fixed
  mixed constructor arguments, shared cases, nested goal order, typed
  receivers, named local parameters and results after bindings.
  Both modes matched 89 data holes across two proof variants. Rechecked
  [the reviewer examples](docs/input-development.md) before requesting fresh
  review of the revised candidate.

- 2026-12-24 — Held `ca48034` for a delayed value lost after an inner
  proof and a false grade for a group of twelve local receivers. Kept
  nested tactic holes separate and indexed the lifetime of local names.
  Verified the 21 new examples and 19 prior comparisons. Separate
  [checks of shadowing and interleaved actions](docs/input-development.md)
  matched all 183 and 192 expected locations respectively.

- 2026-12-24 — Held `aa4c837` after comparing 1,817 new ranges with
  the compiler. Fixed 18 incorrect exclusions and a shadowed section
  parameter. Lean accepted both variants of the new 328 data and 179
  proof positions. A [separate comparison](docs/function-inputs.md#how-often-does-source-review-identify-the-proof-inputs)
  found no hidden program inputs across four call patterns and 23,948
  library signatures. It records the missing proof exclusions as well.

- 2026-12-24 — Held `e4f7e47` for missing and spurious section arguments
  and a proof identifier reaching a report. Used the scopes of local
  variables and helpers to track captured names. Matched all 33
  [reviewer examples](docs/input-development.md#independent-review-of-e4f7e47)
  and checked the types of 92 additional definitions with Lean.

- 2026-12-24 — Held `4af48b1` for proof binders and tactic labels
  mistaken for section arguments. Separated local type binders and
  goal names from outer references. Replayed 41 reviewer files and
  matched the 276 expected locations. Verified 228 data positions in
  [92 more declarations](docs/input-development.md#independent-review-of-4af48b1).

- 2026-12-24 — Held `deddb14` for a name bound in a return type
  that suppressed an outer argument in the body. Kept those scopes
  separate and checked [132 additional functions](docs/input-development.md#independent-review-of-deddb14).
  The new pass matched all 427 data positions in both proof variants.

- 2026-12-24 — Installed `0056626` as v1.14 after two independent
  reviewers cleared the archive. Rechecked the [release and input
  studies](docs/verification-inputs.md), including all 1,846 new
  embedded exclusions in the pinned libraries. Reopened older
  results on desktop and mobile. Recorded remaining source limitations.
  The GitHub creation restriction still applies.

- 2026-12-24 — Verified the [v1.14 name and import results](docs/evidence/v1.14-names.json)
  against new Lean-checked examples. Located the incorrect decisions
  at input classification and spelling-based occurrence checks.

- 2026-12-24 — Followed the public import graph in the pinned
  standard library. Verified that all 1,088 earlier rows kept their
  original roles. Added 1,531 argument and projection rows and
  identified 61 partial accessors. Projected results were checked
  against source positions before and after changing proofs.
- 2026-12-24 — Compared the [reference guide](docs/references.md)
  with the CLI in both modes. A preliminary full-project comparison
  exposed missing accessor warnings in the library itself. Preserved
  canonical identities on those definitions. Fixed false matches
  on field labels, defaulted arguments and local recursive helpers.
  Verified nine new exclusions in the combined library scan against
  Lean and found no removed exclusions.
- 2026-12-24 — Lean confirmed 335 changed proof regions across 79
  individually scanned Init and Std files. Every replaced region in
  these files and the syntax fixtures remains covered. Split the
  name and signature helpers after the first Anvil complexity check.
- 2026-12-24 — Independent review found that an expression-local
  open could make a proof edit fail the error gate. The scanner now
  keeps the example at 100 and recognizes the actual uses of renamed
  operations. Checked the reviewer's local pattern and field examples
  against Lean and added regression tests. A library comparison also
  caught two lost warnings on indexed and piped receivers. Retained
  them and checked both forms with running examples.
- 2026-12-24 — The next independent check identified two omissions
  in parameter defaults. Projected each default in the scope of the
  preceding parameters. Both modes now agree about three real list
  reads and three missing map keys, with no charges for the six
  membership proofs or the three numeric fields in the review sample.
- 2026-12-24 — Reproduced a later parameter hiding an earlier missing
  number and a proof edit changing a callback's score. Earlier defaults
  now use the ordered types and signatures visible at that position.
  Verified the numeric error at 8:42 and the unchanged callback score
  of 100. Lean now reports inferred default roles even for stored tactics.
  The combined library check kept every prior region and found nine new
  ones. Five earlier regions now also cover their surrounding parentheses.
- 2026-12-24 — Reused the declaration binder parser for anonymous
  instances in default values. Kept local argument classification
  inside stored tactics even when Lean knows the type of the parameter.
  Added proof-edit comparisons for both cases and controls that retain
  missing keys and nested callback data.
- 2026-12-24 — Verified and installed `57c44a7` as v1.15. Rechecked
  the [imports, references and offline reports](docs/verification-references.md)
  against the release wheel. Every changed proof range in the pinned
  Init and Std comparison was inside a compiler-confirmed proof term.
  The 27 additional test fixture changes received source review.
  Local quality checks passed after rerunning a timed-out analyzer.
  The GitHub creation restriction remains open.
- 2026-12-24 — A successful full verification on a development
  revision took 1,504 seconds locally during concurrent compiler runs,
  exceeding the old 25-minute manual workflow limit before runner
  setup. Allowed 45 minutes and kept all steps, permissions and merge
  conditions unchanged. Confirmed both action revisions, toolchain and
  schema digests, and all 15 pinned Python package versions. Rehearsed
  the [first review](CONTRIBUTING.md#first-review-and-history-recovery)
  offline with the exact branch tip and its documentation-only root.
  No GitHub runner was started.
- 2026-12-24 — Preserved the [classroom assessment](docs/evidence/v1.15-campus.json)
  and the original answer key digest. Checked the program results with
  Lean before examining each suggestion. Keep assertion labels separate
  from nearby declarations. Revise the three conciseness rules.
- 2026-12-24 — Checked names, effects, the editor and 46 original
  assertions before and after shortening expressions. The first
  corpus pass found a regression at `OnePseudoConsensus.lean:187`.
  Following the [parser](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Parser/Term.lean#L511)
  led to paired six-check examples. Installed v1.15 charged a proof
  inside a callback on line 18 with `↦` and the missing data on
  line 14 with `=>`. Trusted Lean identified line 14 with either
  spelling. Added this case to the same release.
- 2026-12-24 — Recognized both lambda arrows while preserving the
  original text. The paired tests and 43 related cases passed.
  The development comparison restored the CSLib result and added
  one nested conditional in Lean's compiler. Inspected the five
  added proof ranges. Both spellings gave equal summaries and
  scores across 477 lambdas in 145 files. Two long-line highlights
  remained at the configured column 101 in both spellings.
- 2026-12-24 — Candidate 2 passed its 419 automated and 44 browser
  cases. Independent review still found four errors. A nested `bif`
  could take the outer branch's location and an edit could lose a
  second state update. A bare callback argument could lose its known
  type and a second lambda could hide a missing number. Kept the
  candidate for comparison and added the reviewer's cases.
- 2026-12-24 — Inspected changed regions in the Lean library. Found
  a hidden calculation in a pair of divisors, and a recursive call
  hidden in an equation. Extended the tests to cover proof steps
  after a local assignment, both sides of a branch and data arguments
  whose types differ from the calling function's result.
- 2026-12-24 — Candidate 3 cleared the previous four findings.
  The next independent review caught a wrapped pipeline, the second
  goal of a pair constructor and functions returned by a branch.
  Reproduced the errors with Lean. Added checks for reordered fields,
  a tactic shared between proof and data, shadowed names and callbacks
  returned after a local assignment or equation pattern.
- 2026-12-24 — Investigated changed source ranges. In Lean's
  `Fin.find` fixture, both arguments of `i.castLT` are bounds
  proofs. Added a recursive example and a custom `Shelf.castLT`
  method that takes an ordinary number. The scanner uses the declared
  receiver type. A termination hint now ends the returned expression,
  so the preceding branch keeps its bound separate from its value.
- 2026-12-24 — The fourth candidate misread a match passed to a
  function, a second field after `refine` and a function call whose
  argument was a proof. Fixed all three. Added 29 missing values
  across those cases, alias chains and local definitions of `ite`.
  Both modes found all 29. Proof edits preserved the scores. Lean
  accepted 52 checks after the value repairs.
- 2026-12-24 — Independent review of the fifth candidate found a
  shifted callback input under `dite`, proofs inside typed values
  and a missed proof passed through `id`. Added those cases and
  local functions with the same names. Both modes retained all 32
  value locations through proof edits. The completed example passed
  55 Lean checks. The full regression run on the fourth candidate
  also caught a `where finally` clause being read as part of the
  last value. The original deferred-input test now passes.
- 2026-12-24 — Installed and verified `0a6e0d5` as v1.16. Repeated
  the [classroom and library checks](docs/verification-branches.md)
  on the release package. The two threshold faults still require a
  behavioral test. Scores, proof exclusions and file positions now
  agree with the reviewed examples. All local gates passed. The
  GitHub creation restriction remains open.
- 2026-12-24 — Verified 14 installed CLI assessments and 70 reports on
  49 source files. Supplying their relative paths directly restored
  all 32 program links. Recorded the [comparison](docs/evidence/v1.16-projects.json)
  and opened v1.17 for the browser and working copy.
- 2026-12-24 — Added folder selection, path checks, project comparisons
  and relative ZIP entries. Selection read exactly three sources from
  eleven files and sent no requests until assessment. A canceled read
  could not overwrite later work. All 35 focused checks passed.
  Lean's source tree contains 22 empty modules. Folder reviews now
  preserve them along with unchanged UTF-8 byte order marks and line
  endings. Flat input keeps the previous nonempty text requirement.
- 2026-12-24 — Independent review of the first folder build found an
  uppercase Greek filename that escaped collision checks. The editor
  could also miss its target after a lone carriage return. Reproduced
  both issues. Decomposing characters before changing case and
  recomposing afterward gave consistent results in 18,987 Unicode families.
  Chromium and Python agreed on how to group all 39,283 spellings.
  Selection now follows original source columns and scrolling follows
  the displayed line. All 38 focused checks passed.
- 2026-12-24 — Reproduced a lost draft after a browser accepted a newer
  Unicode character that the server rejected. The editor now checks the
  server’s unassigned ranges locally before replacing a folder or pasted
  text. Verified all 1,114,112 code points against Python 3.12, tested
  name families on Python 3.11 through 3.13 and passed 40 focused checks.
- 2026-12-24 — Installed v1.17.0 from `95723fd` and checked the wheel
  on Python 3.11, 3.12 and 3.13. Both independent reviews cleared the
  revised source. A full rerun completed the previously timed-out
  analyzer. Cross-browser replays, rollback and all local gates passed.
  The GitHub integration still lacks repository creation access.
- 2026-12-24 — Reproduced one false error in the course project, then
  checked the other examples in the same files. Editing six proofs
  produced twelve new findings. A trusted original program confirmed
  errors in both directions. Planned fixes for the observed forms.
- 2026-12-24 — Repaired the six coursework examples and tested
  operand precedence on 1,412 expressions accepted by Lean. Restored
  all ten library declarations affected by the separate spelling of
  `>>=`. Checked predicate aliases and prefix, postfix and delimited
  forms. The 24 independent labels and all 38 focused tests passed.
- 2026-12-24 — Independent review identified four errors in the
  first candidate. Restored five program holes under mixed products,
  sums and a shadowed type name. Corrected two proof judgments by
  counting section inputs and respecting application precedence.
  Replayed all ten reviewer inputs and 54 focused tests. Rechecked
  six changed library files. Two contained newly recognized proofs,
  and the other four again matched the previous release.
- 2026-12-24 — A complete archive comparison and second code review
  found three more cases in which a proof changed the score. Kept
  existential binders inside their propositions, grouped repeated
  notation arguments and counted explicit section inputs used in
  constructors and fields. Replayed 27 original reviewer programs,
  62 focused tests and all 1,412 compiler-labelled expressions.
  Both CLI modes agreed on the 24 independent labels and on the
  tutorial repair from 69 to 100. The proof edit stayed at 100.
- 2026-12-24 — The third independent review found that a custom
  existential symbol could hide a value and an ASCII binder could
  introduce a false section parameter. Applied the same binding rules
  to both spellings. Checked visible notation, typed binders, infix
  and prefix operators, scope exit and nested applications. Replayed
  all 43 reviewed programs in source mode and compared three new
  groups directly with Lean. Retained all seven data holes from the
  first two groups and four in the additional operator cases.
- 2026-12-24 — A fourth code review identified an outer equality,
  a data wrapper and whitespace separating a binder from its name.
  Preserved the spelling of literal atoms and fed each recognized
  occurrence through the enclosing operator precedence rules.
  Verified 57 original reviewer programs and 30 additional
  combinations. All 13 missing values and 17 proofs in that group
  agreed with Lean. Across the three source archives, inspected the
  newly included executable functions and newly excluded proofs.
- 2026-12-24 — The fifth review found that a shared first token could
  hide a genuine existential binder. The security review found repeated
  scans over the same names. Required a complete leading form and indexed
  typed binders once per expression. Covered all 102 expressions across
  six notation styles, including six typed lambdas previously missed.
  Two more programs distinguish 20 proofs from 11 missing values. At
  the search limit, keep an ambiguous declaration visible even when
  its notation was declared after eight others with the same marker.
- 2026-12-24 — The independent reviewers cleared all twelve code
  findings and the repeated name scans. The [installed release](docs/evidence/v1.18-release.json)
  reproduced the course, tutorial and compiler checks. Reopened
  historical reports at two widths. Verified the package and rollback.
  The owner supplied the GitHub repository during local release verification.
  Entered operation for review 22 with zero empty rounds.

- 2026-12-24 — The owner created Lean-Assessment-Tool and requested
  Apache-2.0. Packaging patch 1.18.1 preserves the assessment contract
  and the development history. The required `build` check also applies
  to initial branch creation. Verify the license and notice in the wheel
  and validate the proposed commit on GitHub before creating `main`.
- 2026-12-24 — GitHub rejected the first `main` push because `build`
  had yet to run. It designated `build/lean-code-assesser` as the
  protected default branch on the first successful branch push. At
  `c089db4` a fresh GitHub clone contained all 177 commits. Python
  3.13 without Lean produced all five original reports byte for byte.
  The independent review caught an outdated build requirement in the
  README and a hard-coded branch name. Recheck the default branch
  and inspect comments on each proposed commit before merging.

- 2026-12-24 — The runner image included a system Chromium ahead
  of the Playwright build. Three GitHub builds stalled on a Unicode
  directory name. All 52 browser tests passed locally on the pinned
  build. Select that build and UTF-8 in CI. Record the actual provider
  and version. Keep the full directory case.
- 2026-12-24 — 112 installed CLI runs over independently labelled
  inputs found the 60 exact warning positions and three continuations.
  None of the 13 likely cross-path links were shown. In 48 offline
  views active exclusions and adjusted rule limits were absent.
  Require both improvements and the evidence above for v1.19.

- 2026-12-24 — [The packaging patch](docs/evidence/v1.18.1-release.json)
  passed locally and on GitHub. [PR #1](https://github.com/up2itnow0822/Lean-Assessment-Tool/pull/1)
  merged at `a43556f` with all checks green and feedback resolved.
  [The protected branch build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51648451538)
  repeated 514 passing tests. GitHub identifies Apache-2.0.
- 2026-12-24 — Review of v1.19 caught location mistakes around
  declarations and malformed links in saved reports. Corrected both.
  [PR #2](https://github.com/up2itnow0822/Lean-Assessment-Tool/pull/2)
  passed the live merge gate. Verified both parents and the identical
  tree, installed the tested wheel offline and reproduced the five
  example exports. Entered operation with no empty reviews.

- 2026-12-24 — On v1.19, a public `main` received a failing 69 for
  an English sentence. The source and trusted compiler paths both
  identified 26 of 30 marked program placeholders and five additional
  ones in sample code. Pinned the Verso grammar and verified 18
  original examples using the real parser in an offline Lake project.

- 2026-12-24 — Installed v1.20.0 from [PR #3](https://github.com/up2itnow0822/Lean-Assessment-Tool/pull/3)
  after both checks passed and all comments were resolved. The
  [reviewed build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51666902041)
  and [local release](docs/evidence/v1.20-release.json) passed 606 tests.
  Verified the protected tree, all five example exports, 193 program
  locations in 238 files and 910 saved report views. A separate
  [repeat build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51670931989)
  on the protected merge `90eb2b3` passed all 547 unit and integration
  tests and 59 browser tests on the same tree.

- 2026-12-24 — Confirmed the limits on 320 and 1,366 pixel screens.
  Checked 2,254 pure comparisons in the branch controls and 216 in
  the layout study with Lean. Compare like-for-like exclusions, locations
  and policy gates in the installed upgrade.

- 2026-12-24 — The development viewer visited 36,433 program rows
  across 3,090 pages in all 100 large v1.20 reports. Compared 19,423
  direct references each way, then re-exported the original JSON bytes.
  The telescope workshop produced 13 source observations, including all
  six dimensions. Lean caught five failed checks at the expected lines.
  Next verify the packaged version independently, including earlier
  reports, the access checks and both layout preferences.

- 2026-12-24 — The first v1.21 archive passed 557 unit and integration
  tests and 65 browser tests. Independent review identified eight issues,
  including overlapping feedback about duplicate names. Reproduced them
  in the workbench and in source and trusted assessments. The independent
  security review also required a fix for the duplicate target. Preserve
  quoted dots while recognizing equivalent spellings, including in old
  saved reports. Recheck compiler-confirmed data terms, proof changes,
  observable tests, layout, shadowing and Boolean patterns.
- 2026-12-24 — Byte-matched the 2,890 Lean editor indexes to the release
  sources. Defined a comparison on unique same-file program pairs in
  2,302 diagnostic files and 588 validation files. On the diagnostic set
  the development version matched 33,750 of 36,405 indexed pairs, up from
  31,309. The index and the source graph both have limitations. Test both
  directions again on the packaged candidate. The source comparison found
  51 additional bounds-proof operands and one more precise proof range
  after recognizing borrowed arguments and explicitly shown evidence.

- 2026-12-24 — The second v1.21 archive passed 577 unit and integration
  tests, 67 browser tests and all 69 acceptance checks. Independent review
  still found a program gate that changed in both directions under local
  aliases, ordinary calls mistaken for tactics, and missing methods on
  typed file values. The security reviewer independently reproduced the gate
  reversal. Hold the merge. After the fixes, all 784 labelled alias cases
  matched in both modes and the three review files matched all 108 eligible
  indexed references. Confirm on a new archive and recheck the full corpus.
- 2026-12-24 — The new type tests restored six definitions returning `ℝ≥0∞`
  in two CSLib files and retained four numeric operands. Verified the notation
  scopes against Mathlib and compared a small local equivalent with Lean.
  Regression coverage now includes ambiguous receivers, incomplete calls,
  nested argument projections and piped methods.

- 2026-12-24 — The third archive failed the duplicate-name browser case.
  The code reviewer reproduced it, along with two ways to score proof
  placeholders and nine lost program links after a completed tactic.
  The security reviewer confirmed the gate fixes from the prior build
  and also flagged the display. Kept this revision out of the merge.
- 2026-12-24 — Reproduced the failures before fixing them. Across five
  proof layouts the source and trusted readers now keep 12 links and one
  connected group. The additional method example agrees on all 87 uses.
  Both readers located 300 program placeholders and excluded 300 proofs
  under 15 forms of local alias. A full pilot exposed unintended changes
  to written signatures. After restoring them, a focused rerun of all 70
  changed files found five reports differing from the third archive.
  The 21 additional occurrences all had multiple destinations with the
  exact same spelling. The viewer keeps the warning and disables the link.
  Recheck the full packaged build and resubmit for both independent reviews.

- 2026-12-24 — The fourth archive restored the duplicate warning, earlier
  proof boundaries and all 87 methods and uses in the additional example.
  Its complete source comparison confirmed that only five duplicate-name
  reports changed. Both reviews found further issues with typed proofs,
  local families, braced tactics and references across branches. Kept
  this revision out of the merge.
- 2026-12-24 — For the next candidate, the source reader and Lean agree on
  140 local applications across two layouts and 260 typed values. The
  latter include 130 proofs and 170 missing values in 130 programs.
  Replayed all seven code examples and 16 separate alias controls. Changes
  to an excluded proof now preserve all 17 method links in the paired
  branch examples and all five Boolean findings in the paired return
  examples. One shared list of program positions supplies the result
  and its direct branches. Revalidate the packaged revision.

- 2026-12-24 — Both reviewers rejected the fifth archive. An inner
  binding could alter the next line's score and the evidence shown in
  an excerpt. The code reviewer also found proof diagnostics in typed
  branches and three missing method links. Anvil flagged one complex
  reader. Kept the revision out of the merge.
- 2026-12-24 — Separated the end of an initializer from the end of a
  statement. Verified 80 nested bindings and 21 calls with explicit
  proof arguments in both readers. Replayed all eight examples from
  the code review and 14 controls from the security review. All three
  spellings of the method example retain 12 links. The new type tests
  cover 304 parenthesized expressions and 192 shown expressions, with
  248 proofs and 336 missing values. Each program error has a checked
  location. Repeat against the installed package and its full review.

- 2026-12-24 — Rejected the sixth archive. Colons in list operators
  could hide an unfinished comparison. A binding in a lambda or in
  an initializer on the definition line could escape its scope.
  A separate security review found three missed errors when a shown
  value appeared before the next statement.
- 2026-12-24 — Both readers now report all seven missing values in the
  14 reviewed examples, including the three previously missed. All 16
  unfinished list operands and eight program links agree with Lean.
  Checked 84 nested bindings across seven layouts, 36 proof continuations,
  28 returned values and 64 branches or statements. The scanner now
  bounds each binding by its enclosing initializer. A full pilot removed
  six more incorrect spacing warnings from three files. Follow-up tests
  with 12 custom operators and separate scoped and local notation also
  pass. Recheck the packaged build and obtain both independent reviews.

- 2026-12-25 — Rejected the seventh archive. A tuple could lose a
  missing number from its first component. A proof on the definition
  line could hide the next statement, and a type alias in a quantified
  proof could outlive it. Opening custom notation inside a term could
  exchange a program error and an excluded proof.
- 2026-12-25 — Both readers now agree on 170 exact locations and 116
  references across 13 files from the reviews, with 176 successful
  executable checks. Separate tests cover 216 shown components,
  216 local bindings, 48 quantified examples and 52 uses of locally
  opened syntax. Nine ordinary annotations after a scoped operator
  retain their spacing warnings. Repeat the full checks on the packaged
  version before deciding whether to release.

- 2026-12-25 — Rejected the eighth archive. The comma in a quantified
  hypothesis could end a surrounding namespace early and hide a program
  hole. An ungrouped proof initializer could fail the gate and expose a
  binder in exported evidence. Both readers now agree on 69 exact error
  locations and 83 local references across six review files with 80
  executable checks. Twelve separate source controls check the gate
  and the absence of a proof marker from all five exports.
- 2026-12-25 — A false reference from a transition proof prompted an
  independent census of all 508 CSLib example commands. Separate files
  and the project now agree with all 449 proof and 59 program labels.
  Eight additional rail projects reverse each proof case into a program
  case. Lean accepted all 96 expected sorts and rejected all 96
  opposites. Both readers located the same 48 unfinished values.
  Repeat the evidence on the installed archive and obtain both reviews.
- 2026-12-25 — Rejected the ninth archive. A program parameter named
  `trivial` could hide a missing value. Witness tactics, local defaults
  and closing notation bars could also change later name resolution.
  Replayed 28 originals in both modes after correcting these cases.
  Each located 19 errors and 60 references across 153 declarations.
  The only overall score difference came from a compiler warning for
  a parameter used solely as evidence. The gate results agreed.
- 2026-12-25 — A separate comparison exposed eight inferred proofs left
  in scope. Followed short result paths and checked 192 additional
  cases with Lean. Both readers found the same 42 missing program
  values and excluded all 96 proof variants. A first attempt dropped
  calls when a trailing helper shadowed a proof function. Indexing the
  helper names first restored all 564 continuation and 606 trailing
  call sites. The archive pilot now also excludes a local proof returned
  by a match in `tests/elab/1026.lean`. Repeat on the installed wheel.
- 2026-12-25 — This branch exceeded a single page of GitHub commits.
  The merge check now follows the full list, rejecting missing or repeated
  identifiers and changed snapshots. Four live pages returned the same
  31 commits and comment records as a single page on pull request 3.
  Require fresh independent review and complete checks on the next head.
- 2026-12-25 — Rejected the tenth archive. A numerical helper named
  `trivial` could conceal the missing amount on an invoice. A reused
  parameter could also change which calls appeared in **Programs**.
  Repeated witness tactics and custom operators affected the next
  component of a pair. Replayed 21 files and nine same-path comparisons
  with each reader after the fixes. Both located all 69 program errors
  and 56 references and excluded the same eight proofs. The replay now
  distinguishes an existing error from a newly introduced one.
- 2026-12-25 — A further check gave the same error count but three
  incorrect locations when a local function changed the meaning of
  `p` from a proposition to a type. Resolve dependent arguments and
  results in order. Lean and the scanner now agree on the positions of
  all 24 program holes and 24 proof markers in pairs of local functions,
  plus five unfinished callback arguments. The guide's invoice went
  from 69 to 97 with a verified total of 9. Swapping two proof helpers
  preserved the score, links and gate. Repeat from an installed archive,
  compare all source files and obtain fresh independent reviews.
- 2026-12-25 — Rejected the eleventh archive. Reusing a type parameter
  could hide a missing number, grade a proof or expose a proof-local
  name in a report. Resolve each callback where its type was written.
  Both readers located 143 errors and 68 links in 20 files and kept
  the proof-only marker out of all five export formats. In a separate
  192-case test, both matched all 100 error sites, 100 proof terms
  and 192 references. Lean accepted all 96 executable checks. The
  new guide example reports only line 4. Both repaired totals equal 9.
  Across 9,246 files the sole change from the last attempt concerns
  six proof arguments in Lean's range iterators. Confirm with the
  installed wheel, rerun the full checks and repeat independent review.
- 2026-12-25 — Rejected the twelfth archive. A later parameter named
  `Pass` changed how an earlier fee calculation was graded. Review the
  types in order, including inside callbacks, type families and helpers.
  The source reader and Lean now agree on 105 missing values and 71
  links in the 11-file replay. Across 152 additional cases both located
  120 unfinished values and left 32 proofs out of the score. The new
  fare example reports line 5 only, and both repairs give 9. Also
  isolate unification hints and trace direct calls to untyped helpers.
  Repeat the corpus comparison, independent reviews and installed checks.
- 2026-12-25 — Held the thirteenth archive after both independent
  reviews passed. A separate comparison with compiler references
  uncovered two missing links to `α` in Lean's `grind_11690` test.
  Keep inferred section parameters local to each declaration and
  distinguish named unification hints from their proofs. In paired
  examples both readers now locate 13 unfinished values around
  arithmetic and 12 more across the six operators. Custom grammar can
  take proofs. Check its visibility in the defining file and across
  imports. Three additional examples with typed receivers and aliases
  match Lean at ten program errors and five executable checks. Repeat
  independent review and verification against the installed revision.
- 2026-12-25 — Held the fourteenth archive after both independent
  reviews found a proof passed through a pipeline reaching exported
  findings. It lowered the score from 99 to 69 and failed the error gate.
  Require a colon before treating a group as a type annotation. Check
  arithmetic on both sides of a call, including inside branches and
  local bindings. Match the compiler at 54 missing values in the review
  cases. Check imported scoped notation in both file orders. Four more
  examples exercise fields and functions with type-level bindings. Both
  readers agree on the 22 missing values and seven executable guards.
  Repeat both reviews, the installed comparisons and the full test suite.
- 2026-12-25 — Held the fifteenth archive. A later type binding ended
  an earlier alias too soon. It could introduce an unused section
  parameter, move a finding from a value to a proof or reverse a
  cohesion gate. Both readers now agree on 94 missing values, 46
  guards and 105 links in 22 files. Compare a wider set against fresh
  compiler indexes. Check both the ten-dependency default and an
  eleventh genuine use. Read parentheses around entire function values.
  The offline CSLib interface also needed a refresh for 48 argument roles
  and four parameter counts. Check regeneration from the pinned archive
  and the 401-file study in the protected build. Repeat independent
  reviews and all release checks on the resulting package.
- 2026-12-25 — Held the sixteenth archive. A name in a local type
  escaped into a later statement. It could hide a second error in
  a baseline comparison, penalize a proof edit or introduce a false
  dependency. Use one lexical boundary for both readers and test
  the new error and the cohesion threshold separately. An additional
  comparison found three missed values in local calls with named
  inputs. Follow the remaining arguments and record default information
  for the 119 explicit inputs of the 49 CSLib signatures that include
  proofs. Recheck the exact wheel, all examples, saved reports, source
  files and both independent reviews before proposing a merge.
- 2026-12-25 — Held the seventeenth archive before specialist review.
  Anvil flagged the number of branches in section variable registration.
  Separate the function signature lookup from registration and verify
  both the generated interface and the unchanged behavior on the
  9,246-file comparison before release.
- 2026-12-25 — Held the eighteenth archive after both reviewers
  reproduced a reversal of proof and data inputs. Lean can fill
  defaults when a function is saved, even without a written argument.
  Apply that rule to local helpers, methods, imported definitions and
  grouped calls. Check the exact value locations, private proof names
  in saved and printed reports, and the effect of a completed proof on
  the cohesion threshold. Verify the dependency of a named input on an
  earlier argument using its type. Compare the compiler signatures for
  the affected range loops. Repeat the release checks and both
  independent reviews on the same revision.
- 2026-12-25 — Held the nineteenth archive after an independent review
  found a named argument that determined two earlier inputs. The source
  reader misplaced ten of twenty missing values. Follow the chain through
  the type of each argument and verify completed programs with both
  cohesion gates. Check default annotations, explicit calls and the
  ticket example. The source comparison also exposed constructor labels
  and pattern variables counted as calls. Verify named and positional
  fields, sibling arms, recursive fields and overloaded methods against
  Lean. Repeat the repository checks, clean installs, complete source
  comparison, new user journeys and both independent reviews before
  proposing a merge.
- 2026-12-25 — Held the twentieth archive. Both reviewers observed that
  adding parentheses to a comparison exposed a private proof name and
  hid a missing value. A later binder could also capture a default that
  referred to an earlier argument. Resolve defaults in their original
  scope. Compare inferred and explicit type arguments with Lean, including
  project helpers and repeated names. Test missing amounts and completed
  proofs in saved reports, print, the baseline comparison and the cohesion
  gate. Repeat the full source study, installations and independent reviews
  before proposing a merge.
- 2026-12-25 — Held the twenty-first archive. Independent reviewers
  showed that a named value passed through `id`, nested conditions and
  short function aliases could reverse which input was missing. Check
  inferred and written types against Lean. Distinguish a helper that
  supplies a proof in a signature from a program call to that same helper.
  Verify the amount and proof examples, including imports, argument
  order, saved and printed copies, score gates and repairs. Repeat the
  complete source comparison, clean installs, all user journeys and both
  independent reviews before proposing a merge.
- 2026-12-25 — Held the twenty-second archive. An explicit type or local
  alias on a proof exposed a private name. Saved prices could lose
  a fee when numeric inputs or local arguments were supplied by name.
  A missing value in a compound comparison could go unreported. Check
  both directions of each example, compare numeric inference with Lean,
  and verify proof-only edits, paired fields, real error locations and
  saved reports. Repeat the source study, installations, user journeys
  and independent reviews before proposing a merge.
- 2026-12-25 — Held the twenty-third archive. A grouped parameter or
  an exponent with an explicit type could move an error from a fee
  into its approval and expose a proof-local name in print. An alias
  for a function returning evidence changed the cohesion score.
  In paired fields and collections the reader could miss an unfinished
  charge or mark a proof as an error. Compare these cases with Lean,
  check error positions and private names through saved and printed
  copies, and repeat all tests, source comparisons and both independent
  reviews before proposing a merge.
- 2026-12-26 — Held the twenty-fourth archive. Both reviewers supplied
  reproducible examples before their sessions ended. Neither signed
  off. Reusing a price name inside a match or a condition could
  disclose a private approval and change the score. A saved function
  could exchange a proof and a charge when its type included a local
  variable, a lookup or a pattern. Require identical findings across
  binder renamings, exact source and compiler locations, clean private
  reports, full installation checks and two fresh independent reviews.
- 2026-12-26 — Held the twenty-fifth archive. Both independent reviewers
  requested changes. A method on a proof could hide a calculation. Named
  pattern fields, computed subjects and identity pipelines could exchange
  a proof with an amount. For a saved call, a named index, an inferred
  price or a callback shadowing `id` could shift the remaining inputs.
  Rebuilding CSLib also changed six module records. Require a byte-for-byte
  rebuild, labelled locations and links in the returned examples, proof
  privacy in every export, the full suite and two new reviews.
- 2026-12-26 — Held the twenty-sixth archive. Both reviewers requested
  changes. A default written with `optParam` could hide a price or
  expose a proof. A bound, comparison, method receiver, saved function
  or mixed pipeline could also misidentify an input. The grammar check
  caught three missing term starters. Require each example in both
  readers, proof edits across all five exports, Lean's complete starter
  inventory, equivalent named array updates and fresh independent reviews.
- 2026-12-26 — Held the twenty-seventh archive. Both reviewers requested
  changes. A selected function with renamed parameters could exchange
  a proof with a price. A missing number in a finite bound could escape
  the regression gate, and a callback in a type could expose proof text.
  Renaming an unrelated theorem could change an earlier dependency.
  Four tests also found a method chosen through a duplicate name.
  Require both readers to agree on all returned examples, gate new
  missing values, preserve private proof edits across the five exports
  and respect declaration order. Require two new independent reviews.
- 2026-12-26 — Rechecked 102 unfinished inputs in type bounds and
  short functions. Source and trusted review found every labelled site
  and cleared each after repair. The previous and current versions of
  the reader agreed on 64,035 distinct type expressions. The separate
  source comparisons found no missed labels over 12,586 expressions,
  8,972 branches and two additional sets of 13,827 and 3,360 cases.
  Forty-one scope, import and dependency tests passed. These checks
  do not replace independent review of the packaged revision.
- 2026-12-26 — Held the twenty-eighth archive. Both reviewers requested
  changes. Selecting a function inside a bound could expose proof text.
  A missing amount could escape a check in a condition, a match subject
  or a collection lookup. An argument label could change the cohesion
  score by pointing to an unrelated definition. Retest the reported
  examples against the installed package and require fresh reviews.
- 2026-12-26 — Compared 50 files with independent Lean locations and
  named program uses during development. Both readers located 1,878
  unfinished values, confirmed 1,305 repairs and matched 2,872 program
  links across 2,953 declarations. Lean identified two further missing
  values in tactics. Checked all five exports for private markers.
  In the 9,246-file comparison, separating tactic names from program
  uses removed 13 spurious links to `exact` and `my_intro`. Neither
  change lost a link confirmed by the index.
- 2026-12-26 — Held the twenty-ninth archive. The CSLib interface
  comparison stopped at line 53. An infix notation was mistaken for a
  literal opener. Both reviewers also found missed amounts and proof
  content in reports involving lookups, folds and conditional tests.
  Applying a function returned by a recursor, using a tactic wrapper or
  calling a method inside a type could change the gate decision.
  Require replay of the original cases on a new installation.
- 2026-12-26 — Rebuilt the 615,581-byte CSLib interface exactly.
  Both readers passed 288 missing-value and repair cases and 38
  comparisons with a retained error in each function. Checked 46
  executable examples for nested tactics and methods. The palindrome
  example in the Lean distribution exposed two uses of a Boolean
  method as a proposition. The source reader now excludes both proofs
  and preserves both evaluations. Rechecked 8,972 branch expressions
  and 17,187 further cases against Lean after fixing a mix-up between
  core functions with recorded inputs and project declarations.
  Independent review and the full installed checks remain open.
- 2026-12-26 — Held the thirtieth candidate. Both reviewers found
  cases where a list lookup, method, tactic wrapper or callback could
  hide an amount or include an identifier from a proof. A local
  parameter could also send a link to the wrong method.
- 2026-12-26 — Replayed both reviewers' source cases with no failed
  expectations. Compared 1,384 lookups and 1,764 collection callbacks
  with labeled Lean examples. Each case supplied one proof and one
  missing amount, in both input orders across the study. Checked 8,972
  branch expressions and 17,187 further expressions against Lean.
  Both readers reported the same missing distance at line 6, column
  41 of the [price example](docs/programs.md#why-does-the-report-flag-just-one-missing-input).
  Giving the distance cleared the error gate. Verified all 30 exports
  and ran the repaired guard. The CSLib interface rebuilt identically.
  Keep the merge on hold for fresh packaged checks and independent
  review of the exact revision.
- 2026-12-26 — Held candidate 31 (`c71c3b8`). The code and security
  reviews reproduced missing program findings and proof-only names in
  reports after an optional lookup, a vector index, a default argument
  or a copied callback. A shadowed name also changed a method link.
- 2026-12-26 — Replayed 17 code and 20 security groups in source mode.
  Checked 560 compiler-accepted ways to use a saved function. A separate
  study changed the order of the proof and distance in lists, arrays,
  vectors and options. Corrected 46 mismatches and matched all 288
  positions. Comparing the changes with Lean's index exposed a false
  method link in Lake. Require a known result before linking a call
  through a function parameter.
- 2026-12-26 — Ran [the delivery](docs/programs.md#which-value-is-missing-after-a-map)
  and [price](docs/programs.md#why-does-the-report-flag-just-one-missing-input)
  exercises with both readers. The first missing distance was at line
  8, column 52 and the second at line 6, column 41. Checked the error
  gates before and after entering six miles, all 60 exports and both
  repaired calculations. Installed testing and independent review of
  the proposed revision remain open.

- 2026-12-26 — Held `ae26500` after both independent reviews requested
  changes. Confirmed that a missing fee or seat count could pass, a proof
  could fail the gate and private proof names could reach saved reports.
  Calling a method on a function's result also selected the wrong local
  definition. The earlier revision failed 119 of 301 targeted source
  checks and 11 of 20 security review cases.
- 2026-12-26 — Replayed the 301 checks and 20 cases in the development
  checkout. Compared 276 mapping examples and 324 cases with independent
  labels. Verified 420 additional compiler-accepted examples involving
  empty branches, wrappers and higher-order calls. A separate check used
  local declarations named `some` and `pure`. Both readers identified
  the same nine missing amounts after the fix.
- 2026-12-26 — Matched Lean on 52 method uses and 16 missing values in
  data type signatures. Checked the [trip exercise](docs/function-results.md)
  before repair, after supplying the three numbers and with all three
  executable checks. The two readers agreed at each step. Verified all
  30 exports.
- 2026-12-26 — A changed range in Lean's vector library led to nine
  examples with methods after `++`. Both readers now locate all nine
  missing numbers, exclude the matching proofs and omit proof-only
  links. Checked two more cases with a length-changing vector instance.
  Verified local syntax, instances and the end of their scope with five
  executable checks. Rechecked all 48 files mentioning `HAppend`.
  Lean's reference index confirmed both calls to `Vector.cast`, one
  from each padding function. Full installed validation and independent
  review of the revised head remain open.

- 2026-12-26 — Held `cc4f07d` after independent code and security
  reviews found misplaced errors, incorrect method links and proof
  text in exported reports. Reproduced all five code findings and
  three security findings. Rechecked 257 locations in 18 groups, 46
  gate cases, 215 expressions in four forms and 350 exported files
  during development. The security threshold now distinguishes a
  process reference in a proof from the same reference in a program.
- 2026-12-26 — In both readers, located all 480 missing amounts inside
  returned collections and checked all 480 repaired calculations.
  Replayed [the fare and seat exercise](docs/returned-collections.md)
  through both readers and all 40 exports. Only the trusted run
  executed the checks and detected the deliberately wrong seat.
  Compared 96,763 generated expressions for changes to type references.
- 2026-12-26 — Compared changes in the treatment of inherited fields
  and nested constructors with version 1.20. Lean confirmed that 108
  previously flagged placeholders in 15 files lie in proofs. It also
  confirmed that the comma at line 41 of `tests/elab/6354.lean` belongs
  to a proof. Added tests for unknown field types and a proof step that
  looked like a record assignment. Regenerated the 351-module CSLib
  signature table and checked it byte for byte. Anvil quality passed
  across 358 files. Installed verification, a whole-collection comparison
  and independent reviews of the new revision remain open.

- 2026-12-26 — Held `8b299ce` after independent reviewers reported
  four code findings and five boundary findings. All 96 acceptance
  checks passed on that revision. Reproduced a missing number and a
  false proof finding in the same conditional and added
  [an exercise](docs/record-inputs.md) that teaches the distinction.
  Both readers now locate the missing input at line 12, column 36.
  After repair Lean accepts both parcel counts and pinpoints a
  deliberately wrong expectation at line 13. Compared 40 exports.
- Checked inherited propositions, local type names and 22 constructor
  expressions. Lean confirmed eight additional proof omissions, bringing
  the comparison with v1.20 to 116 placeholders in 16 files. Regenerated
  the CSLib table after confirming the inherited proposition in
  `Turing.MultiTapeTM.deterministic`.
- Traced 140 missing values through 94 method calls and 64 more through
  39 collection transformations, including finite bounds. Compared
  local and standard versions of `List.map`. A whole-collection run
  caught five lost program references across four files. Restored
  all five and added examples where a method with a default proof
  receives a missing number through a pipe. Installed checks and
  independent review of the revised code remain open.
- 2026-12-26 — Held `cbb8200` after independent reviews found that
  optional records, collection transformations and lookups could
  reverse proof and program positions. A local `some` could hide a
  missing amount. An ordinary `.some` could let proof edits change
  all six dimensions. One installed replay also exposed a proof name
  when a function returned by `List.head` took another argument.
- Checked both readers on 53 nested records and 106 method calls.
  Verified which argument Lean treats as data, including two function
  types with identical arrows and different methods. Changed the proof
  alone and compared scores. The corrected security replay opened
  36 saved reports without exposing the embedded proof name.
- Checked five previously unknown positions against CSLib source.
  `State.proc`, `Adapter.read`, `Adapter.action` and the two configuration
  maps in `Follows` return structures. Regenerated the CSLib index.
  Retained direct constructor types from Lean for 876 library signatures.
  Independent reviews and checks on the next revision remain open.

- 2026-12-26 — Held `c7c7f1b` after five independent code findings
  and three security findings. A proof and an amount could switch roles
  after a getter, a map or a saved function. Some anonymous records
  lost their field order inside a collection. Both could change a gate.
- Tested 82 collection and callback inputs, including 24 with no written
  result type. Checked exact error positions, proof edits, all five
  formats and a security threshold. Lean checked the repaired numbers
  and 245 calculations using selected functions. In [the weekend fare
  example](docs/guide.md#which-method-prices-the-trip) both readers
  link `price` to `Weekend.bill` and identify the missing distance at
  line 8, column 38. Lean confirms that the repaired price is 16.
- Regenerated 336 input and result layouts from Lean and checked four
  additional CSLib record aliases against their declarations. Anvil
  quality passed on 374 files before packaging, with all three
  Pyright batches complete.
- A comparison of every reference in two review files found 12 missing
  links. Six were methods on a callback parameter and six followed a
  getter in the same identifier. After the fix both readers agree on
  all 676 references per file. Added 160 regression cases and checked
  the calculated results with Lean. In a separate group of 280 cases,
  both readers found the correct error and method in every example.
  Full checks, the library comparison and independent reviews of this
  revision are open.

- 2026-12-26 — Held `caf90e6` after four independent code findings and
  three security findings. Two function types can accept the same
  arguments but give different meanings to a method call. We could
  flag the proof and miss the distance. We also lost the order of
  fields inside some records selected from a collection.
- Added 158 fare examples and 45 record examples. In [the two
  routes](docs/guide.md#why-do-the-two-missing-distances-appear-in-different-columns)
  both readers now identify the distances at line 11, column 57
  and line 12, column 41. Lean checks the repaired fares of 8 and
  28. Both readers find the same direct methods in the report.
- Compared 740 expressions with Lean's inferred types. In a separate
  exercise we used each of the first 516 expressions in three call
  forms. Lean accepted 1,343 of the 1,548 calls. For every accepted
  call both readers located the missing amount, kept the proof
  private in five exports and cleared the error on repair. A further
  204 calculations checked helpers that can take a fallback later.
  We found and corrected 18 mistakes in the first reading of those
  examples. The cases exercise related variations of the same rules.
- A lookup returning a record could also wait for its fallback.
  In a five-fare trial the source reader missed three errors. Checked
  540 calls involving lists, arrays, options and vectors. Lean accepted
  the repaired results. Parentheses on the getter still changed
  36 reports. After preserving the remaining input slots, both
  readers located all 540 missing amounts and the correct methods.
- The independent examples on the development build covered
  35 files per reader, 875 missing inputs, 768 checks and four
  references to a process API in data. Both readers agreed on all
  5,432 direct references. The full Anvil quality scan passed on
  378 files. After timeouts, three Pyright workers completed all
  367 Python files within the same time limit. The packaged build
  still needs verification, independent reviews and protected checks.
- 2026-12-26 — Held `43a3769` after six code findings, two security
  findings and a failed CSLib interface comparison. A separate
  regression test reported column 89 in place of 48 inside a nested
  record. The reader had treated a list argument as an index.
- Rebuilt the interface from source. Verified the seven operations
  projected through each of two transition types. Also checked that
  multiset insertion does not produce a list. The generated bytes
  agree with the bundled index.
- Checked 5,069 expressions and calls against Lean-derived expectations.
  The two independent reviewers' original 37 files ran through both
  readers of a development wheel. Each located 1,299 missing values,
  246 process API references in program positions and 1,546 labeled
  method calls across 185 exports. Both retained 1,666 checks.
- Added 150 paired cases for saved getters and expanded the fare
  tests to 196 cases. Checked 748 more record layouts with repaired
  Lean programs. The [packing exercise](docs/guide.md#why-do-three-loose-pieces-and-three-boxes-cost-different-amounts)
  shows why three items can cost 21 and three boxes cost 252. Both
  readers located the three program inputs and suppressed the three
  proof inputs. Only trusted review rejected an incorrect total.
- In a full source comparison, a helper in Lean's formatter lost a
  link to `PendingComment.finalize`. A nine-line example reproduced
  a missing charge and its missing method. Preserved the array's
  element type, then checked 112 local helper variants in both modes.
  Lean confirmed an additional proof in `BitVec.extractAndExtendAux`.
  Recheck the full corpus, package, independent reviews and protected
  checks on the new revision before considering a merge.
- Held `85795d2` after the code and security reviews. A program
  with eight missing inputs passed while changing only the proofs
  failed the same gate. A separate comparison found 140 security
  warnings in proofs across 130 declarations. Neither result was
  acceptable. The trusted reader located the real program inputs.
- Preserved adjacent indices and tracked the order in which a type,
  an argument and a fallback constrain the method. Checked 8,798
  expressions and calls against Lean-derived labels, including 1,599
  combinations of indices, grouped calls and pipes. Also verified 241
  fare calculations and 282 record examples with both readers.
- Replayed the reviewers' 43 original files with a development wheel.
  Each reader found 1,086 missing program inputs, 551 process API
  references in data and 2,310 labeled method links. Checked the gate,
  locations, proof controls and 215 exports per reader. They agreed
  on all 3,178 checks. The [unit exercise](docs/function-inputs.md#why-can-the-same-lookup-produce-a-different-bill)
  shows why two identical counts lead to different bills. All 40
  exports distinguish source review from trusted execution.
- Tested 678 more calculations using lists, arrays, options and
  vectors. Lean accepted all 678 repaired totals. The source reader
  identified all 1,446 missing amounts and all 1,446 corresponding
  process API references in data. It reported none of the matching
  proof references. The cases include a converter named `some`
  and defaults supplied by name before an index.
- Checked 24 calls with two proofs between an indexed value and a
  fee. Both readers found every missing fee, including those in
  list literals. Editing the proofs preserved scores and direct
  references. Lean confirmed both excluded proofs on the `p.copy`
  line in the module example `EqnOptWalk.drop`.
- Held the next candidate after both reviews. A local record could
  acquire its type at a later call, including a saved getter. An
  explicit bounds proof or a tuple projection could lose the selected
  function's input types. In a separate case a numeric literal touched
  a symbol and appeared in an excerpt.
- Replayed 48 review files during development. Each reader located
  3,451 missing values and 1,798 process references in programs,
  matched 5,024 labeled method links and checked 240 exports. The
  2,023 executable checks agreed with Lean. Further tests use 2,556
  concrete totals, including 256 calls through nested projections.
  Lean accepted every total.
- Verified 104 more local calculations in both readers. In 68 a
  later use supplies a record type. The other 36 distinguish saved
  amounts from proof helpers, including rebinding and direct `exact`
  steps. Lean rejected three draft examples with punctuation inside
  an unbraced tactic sequence. Grouping the tactics fixed the examples
  and preserved Lean's rule for semicolons. The [worked lookup](docs/record-inputs.md#where-does-a-saved-lookup-get-its-amount)
  places the missing amount between two proofs and checks the bill.
- 2026-12-26 — Held `f9a691f` after six code and four security findings.
  A stored lookup, pair or method could lose an input or put a proof
  in a program report. The trusted reader could see the type of a tactic
  before Lean assigned its final goal. The release check also found
  a stale CSLib index. In particular, `List.split` returns a pair.
- In development, checked 206 local calculations with both readers.
  The [split bill](docs/record-inputs.md#which-charge-is-missing-from-a-split-bill)
  identified the two missing fees at 10:33 and 11:56. Lean confirmed
  totals of 13 and 11 and rejected the wrong second total. Across 60
  exports, private proof names stayed hidden. The security gate still
  caught the same process reference in each fee.
- Regenerated all 351 CSLib modules and reproduced the index with
  the integrated reader. Preserve 52 signatures with proof inputs
  and the input order of another 411 with concrete return types.
  The first corpus comparison lost two links to locally defined
  equivalences. Verified those references in the source and restored
  them without inferring a target for an unknown method.
- Checked 126 calculations with declarations between a saved
  function and its call. A typed hypothesis had interrupted 16.
  With the fix, the two readers agreed on each draft, repair,
  proof-only change and program-side process reference. The
  permanent test now covers 399 totals, 509 program inputs and
  109 direct method links. The installed release still needs a new
  replay of both independent reviews and a protected build.

- 2026-12-26 — Held `6a68788` after six code review findings and five
  security review findings. A named field could lose its amount. A type
  annotation could make a different billing method appear to apply, and
  a delayed proof passed through a helper could affect the security score.
  The two reviews supplied 69 replay runs, including five focused security
  controls and four checks with individual rules disabled.
- Kept a saved getter's input types through local functions. Followed
  named projections and qualified sums, and separated the two sides of
  [a signed receipt](docs/record-inputs.md#which-half-of-this-receipt-affects-the-price).
  Both readers placed the only missing amount at line 8, column 64.
  The first combined change passed 37 focused tests, including 428 saved
  calculations and 236 later uses. All 180 source runs drawn from the
  last three reviews passed on that staged build.
- A follow-up comparison found five values hidden by returned tactics.
  Another 32 cases exposed a difference between a saved lambda and the
  same definition written with explicit local parameters. Checked those
  results against Lean and expanded the permanent suite to 281 local uses.
- Lean's `doForMutSortPoly.lean` updates a pair inside a loop. A separate
  test with missing inputs exposed a mismatch on the second assignment.
  Kept the declared type of a mutable record within its own scope. The
  18 added calculations bring the total to 299, with 320 program inputs.
  Recheck the packaged build against both reviews, the corpus, the full
  gate and independent critics before merging.

- 2026-12-26 — Held `b7b8a38` after six code findings and four
  security findings. Eight missing numbers passed an error gate, while
  ten edits confined to proofs failed it. Moving an annotation could
  hide a loop update. A saved proof or an implicit assumption could
  change the grade, and a selected billing function could lead to the
  wrong definition.
- Followed record types through mutable assignments and through fallback
  pairs. Lean checked the 230 repaired calculations, including both
  in-range and out-of-range lookups. On the first combined build, source
  review matched 255 missing inputs and 255 process references in separate
  variants and kept the proof markers out of all five exports.
- Expanded that exercise to 250 calculations with 278 program inputs.
  Both readers matched the locations and security controls. In the
  [sensor example](docs/loops.md) only the missing reading affected the
  error gate. Lean rejected the wrong peak at line 15. Checked 80 exports.
  Regenerating the CSLib table classified the final pair accepted by
  `buchiFamily` as data. All 24 interface checks passed.
- A staged wheel passed 32 source replays from the two independent
  reviews. It located 856 missing program inputs and 173 process
  references, checked 1,118 selected methods and retained 1,255
  executable checks across 160 exports. The compiler replay on the
  final wheel is still required.
- Found two more proof-only warnings in braced blocks. After following
  the final action, source review located the exact program input
  in all 42 variants. Lean accepted all 42 repairs. The permanent loop
  suite now covers 258 calculations with 286 program inputs. Additional
  tests cover a proof passed through two saved functions and local or
  scoped declarations of `×` and `×'`. A name defined by a condition
  stays local to its own branches.
- Checked a further 29 cases with chained helpers in both readers. A
  saved intermediate proof followed by `assumption` exposed another
  missed link. Added that combination and separate data controls. The
  local binding tests now cover 375 calculations and 396 program inputs.
  Recheck the installed build, all earlier controls and both independent
  reviews before applying the GitHub merge rules.
- A broader test caught a proof-only warning in `match match … with … with …`.
  Shared the reader for branch boundaries and checked both directions.
  Source review and Lean located all 34 program inputs and 34 process
  references in 31 charges, including six with nested matches. Proof
  edits left scores stable and added no findings. Lean confirmed all
  31 repaired charges and three separate controls.

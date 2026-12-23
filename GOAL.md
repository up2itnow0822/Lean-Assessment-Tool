<!-- ue:goal v1 -->
# Goal: Assess the quality of Lean programs without grading proofs

**Status:** active
**Phase:** operating
**Current version:** v1.8
**Empty review rounds:** 1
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

- The project label is Lean Code Assesser. Use Lean-Code-Assesser on GitHub and lean-assess
  for the executable. Keep the repository private and the tool local. Do not buy services,
  provision billable runners, publish packages or transmit user programs.
- Target Lean 4.38.0-rc2. Python 3.11+ provides a portable offline CLI and local browser app.
  Explicitly trusted elaboration may execute code. Default operation must never do so.
- Treat quality scores as review signals. Compiler success cannot establish intent, runtime
  safety or total correctness. Style conventions and priorities are configurable.
- Operating evidence means running the installed product on genuine source and dedicated
  test cases in this environment. Record evidence gaps honestly. No scheduled automation.
- Local Git preserves all development on the matching branch until the GitHub app can
  create the remote. Remote creation and merge clearance are tracked separately.

## Versions

### v1.0 — Program assessment from source to decision (live: 2026-12-23, local)

All results below were checked on 2026-12-23 at `5643784`.

- [x] End-to-end (default) — the installed dispatch example produced a score of 91 across six dimensions with nine actionable findings and five matching report formats. See [scoring](docs/guide.md).
- [x] Proof boundary — regression pairs passed in both modes. The [corpus study](docs/verification.md) matched 19/19 upstream proof ranges and 598/598 selected typed declarations.
- [x] Turnkey (default) — installed the offline wheel. A fresh environment passed doctor, all CLI exits, a compiler check and a two-module Lake build. Local browser requests and offline exports worked.
- [x] Tested (default) — `tools/verify.sh` passed 69 automated cases and six Chromium journeys. Anvil quality, security, preflight (6/6) and committed-source smoke passed.
- [x] Used (default) — assessed 9,246 readable files from the three trees. Anvil recorded 10/10 acceptance checks covering all 12 requirements. The separate browser review led to fixes for invalid replacement and narrow displays.
- [x] Integration — local JSON and SARIF validation, comparison, exit-code and exact-revision merge policy tests passed. Live GitHub enforcement is separately blocked below.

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

## Blockers

- GitHub's integration refused repository creation with HTTP 403. Local Git remains usable.
  A remote PR and merge require an accessible matching repository.

## Work log

- 2026-12-23 — Installed goal-bill and Anvil 1.8.0. The requested installation test and
  the persistent plugin doctor passed with eight MCP tools. Indexed the three source trees.
  Anvil classified this as Full. Research identified proof/data ambiguity, compile-time
  execution and unsupported syntax as the main design risks.
- 2026-12-23 — Installed and audited v1.0.0 at `5643784`. Preserved the wheel,
  source archive, Git history, reports, check outputs and Anvil UAT ledger outside
  the checkout. The local product is operating under the user's standing authorization.
- 2026-12-23 — Exercised the installed v1.0 build against 443 additional files and
  independent edit, scope, and proof-mutation probes. Opened v1.1.
- 2026-12-23 — Corrected predicate, argument and record handling. The additional
  tests passed in both modes, with 598 matching typed declaration positions
  and the same 9,246-file coverage. Checked the new editing workflow and
  comparisons against a saved v1.0 report. An independent review repeated 72
  CLI reports. A second review found Markdown path interpretation in scope
  summaries, fixed and covered by a rendered-output regression test.
- 2026-12-23 — Installed v1.1.0 at `c839489`. Preserved checks, the ledger, an
  isolated rollback test, wheel, source archive, bundle and example outputs.
  Anvil security, quality and market checks passed on the same revision.
- 2026-12-23 — The installed v1.2 candidate passed all six touch checks and both
  source download journeys. The extended compiler comparison matched 1,406
  positions. Independent review led to two more archive name exclusions and
  explicit coverage for `match` results and shared conditional constructor shapes.
  Both modes retained the unfinished data argument in a Fin branch.
- 2026-12-23 — Installed and audited v1.2.0 at `36a6965`. Preserved the full local
  release and test evidence. The repeat source scan covered 9,246 files.

- 2026-12-23 — Exercised the installed v1.2 on 145 textbook files, a booking
  example, its repair and 209 typed declarations. Lean rejected 141 of the
  declarations. Opened v1.3 to expose this source-mode gap.
- 2026-12-23 — Corrected the first literal tally after deduplicating multiple
  diagnostics on the same line. Scoped overrides now respect section ends.
  Review of four new upstream observations found two valid grouped data
  tactics, leading to a projection fix and a guard against erased arguments
  that happen to leave empty parentheses.
- 2026-12-23 — Replayed 33 independent cases at `d700bed`. Recovered eight
  hidden values, matched 67 compiler errors in trusted review and preserved
  scores and findings in both proof-only pairs. A separate review checked
  77 masked excerpts per export and all 21 original fingerprint identities.
  Documented all four new findings in Lean's tests and added a regression
  for command recovery after a trailing decimal point.

- 2026-12-23 — Verified and installed v1.3.0 at `96780b5`. Archived the complete
  release, CLI reports, Anvil ledger, test runs, source and Git history. The
  wheel SHA-256 is `93b0071698c50398e46a6b0ff39dc828ae68d0d58f8e5f00895ab300582b754f`.

- 2026-12-23 — The v1.3 wheel produced byte-identical examples on Python 3.11,
  3.12 and 3.13 without Lean on PATH. Four builds of a new three-file Lake
  package demonstrated clean, regressed, proof-reflow and repaired states.
  Targeted scans exposed a path issue. Opened v1.4.

- 2026-12-23 — At `f6a9910` both modes retained unchanged findings and
  located every one of 100 SARIF results across 18 anchored bundles.
  Independent review verified 196 more locations and the three fixes for
  invalid paths, quoted modules and Markdown rendering. Added a failing
  regression for an empty project root and fixed it at `a10f4cc`.

- 2026-12-23 — Installed and verified v1.4.0 at `e848077` with wheel SHA-256
  `fc05049cbe9e3f39165f33635c2c9df9d94b7fbb47403a5420fdf7795fa7b254`.
  Preserved release outputs, checks, Git history, source and the UAT ledger.

- 2026-12-23 — Opened v1.5 after testing the installed v1.4.0 at the browser
  file limit, in disconnected reports and against three gate failures.

- 2026-12-23 — Reproduced seven failing assertions before implementing the
  decision labels. Verified the failing gate and advisory-only cases at a
  rounded 100. Moved the New badge outside the ellipsized row title after
  reviewing the 320-pixel result.

- 2026-12-23 — Independent review of `3084f9a` showed that selecting a score
  cleared the file, search, severity and change filters. Reproduced both
  failing controls, aligned the score buttons with the dimension menu and
  rechecked all 16 browser cases. Manual contrast and pagination checks
  supplemented the axe scans at 320 and 1,366 pixels.

- 2026-12-23 — Both installed 100-file journeys produced 100 matching working
  copies and three matching assessment exports. Repeated the 14 accessibility
  checks. Independent review compared 47 cases across both releases and
  checked 94 rendered views. The separate file and comparison filter replay
  passed at `b44cb01`.

- 2026-12-23 — Installed and verified v1.5.0 at `c5ae44f`. All 38 files
  matched the wheel with SHA-256
  `ee4a828090d94ee94bc8e2e6bf05b3ed7c52176e0d86d35cdfeda7dbde397da4`.
  Repeated the 108 proof edits with no difference in any measured result.
  Archived the source, Git history, UAT ledger, checks, wheel and samples.

- 2026-12-23 — Opened v1.6 with two compiler-accepted reproductions. The new
  library study used the four upstream projects read as data. Only original
  fixtures and official toolchain material were trusted.

- 2026-12-23 — At `6228409` the browser and original privacy controls passed.
  Independent review exposed raw attributes, unpaired punctuation, data
  tactics and record modulo in additional accepted inputs. At `9f90eae`
  all ten proof-only comparisons and 60 privacy checks passed. Source review
  still inferred delimiter errors in nine valid local grammar examples.
  ProofWidgets displayed JSX text in an evaluation excerpt. Added regression
  cases for both issues and separate adjacent quotations.

- 2026-12-23 — At `ecb63cb` the independent replay cleared the nine remaining
  source-mode false errors. All eight new malformed controls were reported.
  Replayed the 1,752-file study, upstream fixtures, 108 proof edits and the
  four-tree corpus. The change gained 66 program commands in Lean's tests
  and preserved every proof count. The 28-form grammar test passed in
  installed and source-tree checks.

- 2026-12-23 — Verified all 39 installed files at `b66a17d`. Wheel SHA-256
  `af206fb3dcc9f33b27f16dbdf3701d102eb863170f8bfb56617109354101fe7d`.
  All 18 Anvil checks passed at this revision. The rollback retained the nine
  example finding identities with a zero score change. Preserved the wheel,
  source, Git history, five reports and verification records.

- 2026-12-23 — Built four original two-library Lake packages. Validated all
  eight assessments in both report schemas and checked their source locations.
  A separate review of Verso's source layout established reference links.
  Opened v1.7.

- 2026-12-23 — Shared the module lookup between direct predicates and
  dependencies. Added caller-supplied directories, diagnostic hints and
  keyboard access in offline reports. Focused checks passed on path scope,
  escaping, CLI policies and four browser journeys. Anvil quality and
  security passed before candidate installation.

- 2026-12-23 — Independent review at `be15d61` caught an excluded data
  hole, two false proof regressions, missing hints for project roots
  and import-only files, offscreen headings on long mobile lists and
  a cycle finding beyond the 20,000 limit. Added coverage for each.
  All 15 layout and browser checks passed. A new two-module sample
  agreed with the compiler on eight proofs and three real data holes.

- 2026-12-23 — The retest at `573133c` passed the original controls,
  including a full 20,000-finding comparison. It exposed optional
  quotes on a binder and section variable. Also reproduced two spurious
  unused-parameter warnings and a missed duplicate declaration. Added
  consistent name comparison while retaining the original spelling.
  Lean and source review agreed on all seven holes and eleven proof
  declarations in the expanded example.

- 2026-12-23 — The independent replay confirmed all quoted binder and
  section cases at `78d8264`. A corpus difference showed a reference from
  a `where` keyword to a declaration named `«where»`. The Lean token table
  gave the same 140 bare keywords under Init, Std and Lean. Added a pinned
  export and field-scope checks. All seven name tests and the Anvil quality
  audit passed.

- 2026-12-23 — Matched every direct Verso link against an independent
  lookup and inspected every changed finding across 9,391 individually
  scanned files. Verified operations under all five formats, 108 proof
  edits and twelve data changes with repairs. All 23 focused checks passed.

- 2026-12-23 — All 42 package files matched the installed release at
  `e790cc8`. Wheel SHA-256
  `2e1003fc3e9f5720af3c310ccd53a748481132828c3182fd424f4a2ad31f826f`.
  Verified five formats and three exit codes in a fresh environment,
  checked a real Lake build and retained the complete development history,
  source, prior versions, reports and acceptance records.

- 2026-12-23 — The offline course assessment passed in five revisions.
  Verified all 17 public Git blobs from the lab and four source-only
  assessments of its examples. Retained the baseline, instrumented copies
  and checks for comparison after the repair.

- 2026-12-23 — Reproduced the issue in 14 pairs of original exercises and
  a change between complete proofs. The classroom replay retained 618
  finding identities and all six scores across the 23 proof edits. A
  broader check caught overloaded equality, implicit bindings, bare
  constructors and monadic specifications. Added original compiler cases
  and verified both the CLI gate and a mobile repair in Chromium.

- 2026-12-23 — Installed the first v1.8 candidate at `5d47f23`. The
  compiler comparison agreed on 1,406 declarations. The independent
  reviewers reproduced hidden data values under a local redefinition of
  `Bool`, scoped notation, named arguments and nested result bindings.
  A separate embedded proof leaked a trailing tactic into an excerpt and
  changed an adjacent finding's identity. Added regression pairs for the
  reported cases, retained the first build and repeated the lab scan.

- 2026-12-23 — Three independent reviews confirmed the fixes at `d265dc5`.
  In particular the checks found no proof or literal markers in 160
  outputs. Nine more official modules contained 395 typed positions.
  All 66 changed declarations in that sample agreed with Lean. Eleven
  previously missed positions called for inferred record sorts, the target
  relation in `Trans` and method calls on typed parameters. A corpus
  comparison exposed four multi-field records with named constructors.
  Added regression tests for their field boundaries. All eight focused
  tests passed and Lean agreed on 914 program and 887 proof positions.

- 2026-12-23 — Independent replay of `c8ff5c6` passed the method and
  `Trans` controls. A mixed record exposed proof text after a semicolon,
  and a Boolean outside a record hid a data field of the same name.
  The parser now uses field order and Lean's separate field grammars.
  Both modes identified all 13 original data positions and omitted the
  proof marker in the five formats. The 17-file replay kept 618 identities.

- 2026-12-23 — The compiler bridge now checks result sorts of inductive
  declarations directly. Added ten official modules. The first comparison
  found eight mismatches involving inherited classes, projections and an
  `Option` test. Corrected all eight and preserved a data method with the
  same spelling in a user structure. A separate regression check detected
  explicit universe arguments being mistaken for projections. The original
  specialization check and the new projection pair passed after the fix.

- 2026-12-23 — All 52 focused compiler, record, argument, import, lab and
  schema checks passed together. Added a black-box release check for the
  previously hidden data default and the neighboring proof across five formats.

- 2026-12-23 — All 13 pairs and four standalone controls passed on
  `dd3d1bc`, as did the six original marker comparisons, 39 inheritance
  and projection checks, and a 2,334-position compiler replay. A further
  field check exposed an omitted data method beside a braced proof.
  Added a regression for that case and for a comma inside a quantified
  proof. All 25 targeted tests and the full Anvil quality scan passed.

- 2026-12-23 — Both reviewers cleared `dc58fe7`. A new method error failed
  the gate in both modes. The proof comparisons kept the same scores,
  and all 60 exports excluded the markers. The compiler
  comparison matched 2,334 positions and the source replay matched
  every file from the preceding candidate. Recorded the local study data.

- 2026-12-23 — Installed v1.8.0 at `b0b9bcc` and verified all 44 packaged files.
  The wheel has SHA-256 `8760c88152c582f38de3434c873b3739b536ddfeb6e4fc69aaa69912352df804`.
  Restoring v1.7 reproduced the sample exactly. Reinstalling v1.8 retained all
  nine findings against that baseline. Archived the release, evidence and Git history.

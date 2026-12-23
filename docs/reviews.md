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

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

# Operating reviews

The review unit is the installed application. Every round uses new observations
and fresh external material. Local exercises and selected upstream projects do
not measure adoption, competitor quality or the prevalence of errors.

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

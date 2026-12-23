<!-- ue:goal v1 -->
# Goal: Assess the quality of Lean programs without grading proofs

**Status:** active
**Phase:** build
**Current version:** v1.0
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

### v1.0 — Program assessment from source to decision (live: not yet)
- [ ] End-to-end (default) — demonstrate actionable results in six dimensions and documented scoring.
- [ ] Proof boundary — compare proof mutations, data-producing tactics, nested proofs and proof-only files using both engines.
- [ ] Turnkey (default) — install a wheel into a clean environment, run the CLI, local UI and diagnostics.
- [ ] Tested (default) — pass automated integration, input safety, report, compiler and regression tests.
- [ ] Used (default) — exercise fresh Anvil UAT journeys, review the three source trees and record actual measurements.
- [ ] Integration — validate machine reports, repeatable comparison, CI exit behavior, green checks and review policy.

## Review log

No operating rounds yet.

## Blockers

- GitHub's integration refused repository creation with HTTP 403. Local Git remains usable.
  A remote PR and merge require an accessible matching repository.

## Work log

- 2026-12-23 — Installed goal-bill and Anvil 1.8.0. The requested installation test and
  the persistent plugin doctor passed with eight MCP tools. Indexed the three source trees.
  Anvil classified this as Full. Research identified proof/data ambiguity, compile-time
  execution and unsupported syntax as the main design risks.

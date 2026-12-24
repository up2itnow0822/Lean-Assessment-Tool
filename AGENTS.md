# Lean Assessment Tool

Start by reading the /goal-bill objective and current evidence in GOAL.md and the
operating rules in .agent. Continue until the stated Ultimate Expression is achieved.
Keep an evidence gap or an external blocker visible. Preserve previous versions.

## Contracts

- lean_assess/ is the Python 3.11+ package. Keep the source-only pipeline free of
  subprocesses, project imports, auto-loaded configuration and network requests.
- Only the explicitly trusted CLI path can start the Lean bridge. Never expose it
  through the web app or let a scanned project enable it.
- Exclude proofs before computing any metric, location, score, fingerprint or snippet.
  Prefer explicit uncertainty to reporting a proof as broken code.
- Read imports only from the module header. Use the same names in the scope,
  duplicate checks and graph. Keep quoted identifier components separate from
  following commands. Compare generated locations with tools/HeaderOracle.lean.
- Keep public and internal name lookup separate. Forward visible declarations
  only through selected, unambiguous files. Count only direct program links.
- Findings need stable identifiers, one-based Unicode source locations, actionable
  guidance and an evidence class. Exercise real CLI and browser flows.
- tests/ holds regression tests. examples/ contains original Lean programs.
  docs/ records evidence, limitations and policy. tools/ is for maintainers.
- Use a feature branch. Merge only the reviewed revision with every check green,
  no pending or unresolved feedback, and no bypass. Archive superseded files.
- Keep saved JSON data read-only and local to the browser. The workbench
  validates against its packaged schema. Preserve the original bytes. Test
  the previous v1 shapes and the separate offline document before release.

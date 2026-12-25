# Development and release

Read [GOAL.md](GOAL.md), [.agent](.agent) and [AGENTS.md](AGENTS.md) first.
Keep work on a feature branch. Archive superseded artifacts. Do not commit source
archives, local installation state, access credentials or proprietary assessments.

## Reproduce the checks

The application requires Python 3.11+ and has no third-party Python runtime
dependencies. Building the wheel with SPDX metadata requires setuptools 77.0.3 or newer.
The full development check uses CPython 3.12 on x86-64 Linux,
Node.js, Chromium and the Lean 4.38.0-rc2 distribution on PATH. The
[verification workflow](.github/workflows/verify.yml) pins actions, build/test
wheel hashes, the Lean archive and the published SARIF schema.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install --require-hashes --only-binary :all: -r tools/ci-linux-py312.lock
python -m playwright install chromium
curl -fsSL -o .venv/sarif.json https://json.schemastore.org/sarif-2.1.0.json
echo 'c96eb2d311c37b0a38cbd18c52d79a68f778bbd2d831abed7412d9850740f785  .venv/sarif.json' | sha256sum -c -
LC_ALL=C.UTF-8 ASSESS_PLAYWRIGHT_CHROMIUM=1 SARIF_SCHEMA="$PWD/.venv/sarif.json" bash tools/verify.sh
```

CI also verifies the [CSLib source archive](docs/sources.md#sha-256-checksums)
before extraction. To repeat those checks offline, set `CSLIB_SOURCE` to the
extracted `cslib-4.38.0-rc2` directory before running `tools/verify.sh`.
It regenerates the public interface and checks the labels in 401 files.
These checks read source text and never run the library. See the
[study commands](docs/sources.md#cslib-program-boundaries) for individual runs.

CI selects the Chromium build installed by Playwright and a UTF-8 locale so
directory uploads exercise the full Unicode filenames. Each browser suite prints
its browser provider and version. For a second compatibility check, unset
`ASSESS_PLAYWRIGHT_CHROMIUM` to prefer a system `chromium` on PATH.

Review tool versions in `tools/ci.in` when refreshing the CI lock. Resolve the
wheels for the stated target, verify their origins and recompute hashes. A plain
`python3 -m unittest discover -v` runs the portable tests and reports any missing
optional integrations as skips. Full verification requires those tools and uses
live Lean, HTTP and browser processes.

For an isolated distribution check, run `python3 -m tools.smoke --compiler`.
This builds a wheel without fetching dependencies and installs it in a fresh
virtual environment. It exercises the installed command outside the repository.
Remove the flag to test just source mode. The compiler check builds a small
two-module Lake package created by the test.

After installing a candidate, run `python3 -m tools.acceptance reports`.
Other journeys include `compare`, `moves`, `graph`, `safety`, `trusted`, `scope`, `arguments`,
`conditional`, `literals`, `repository`, `layout`, `markup`, `coursework`, `records`,
`headers`, `documents`, `decisions` and `workshop`. The workshop reproduces
the telescope review with the installed CLI. Run `python3 -m unittest -v
tools.browser_programs` for keyboard, path coverage, in-file navigation
and an end-to-end repair. The document case edits a printed
example and then repairs a real value. It checks the gate, comparison
and all five formats. The header case places a program directly against
a quoted import and checks all five exports in source and trusted modes.
The layout case checks direct predicate imports, selected files, source
directory suggestions and agreement across formats. The markup case
checks a custom quotation, HTML values and an evaluation command in both
source and trusted review. The decision check exercises
a new warning at a rounded score of 100. The repository check exercises targets
under a common root, including a negative test for an outside input. Each
exercises the installed executable. Record real results in an Anvil UAT ledger
for the current commit with coverage for every ID in [SPEC.md](SPEC.md).

Run `python3 -m tools.guard_study /path/to/lean4 /path/to/cslib` with
the trusted compiler. This compares `#guard` start positions with the
standard parser, using only the toolchain's Init grammar. It never loads
the projects' imports. Inspect files with parse errors separately. Run
`python3 -m unittest -v tests.test_assertions tests.test_readings
tests.test_recursive_groups` for the executable cases.

From the checkout, `python3 -m tools.assertion_study regression` prints a
Lean file with 131 checks on six definitions. Append `--answers` to obtain
the independent answer key by line. Compare `original`, `proof-only`,
`regression`, `bad-proof` and `repair`. The generator runs no Lean code.
The integration tests run both the source scanner and the trusted bridge
on those generated files.

For a reproducible test of proof exclusion, run
`python3 -m tools.callback_study both` or
`python3 -m tools.callback_boundaries statements both`. Both print
Lean source. Add `--answers` to get the expected declaration and
position of every missing program argument. The boundary study also
offers `pipelines`, `scopes`, `grouping`, `inline` and `trailing`.
Use `expression`, `continuation` and `actions` to exercise multiline
calls in pure expressions, uses of a `where` helper after a binding,
and sequences in `do` branches. The `jumps` study puts all 30
callback signatures after control transfers with warnings suppressed.
Compare the `proof-tactic` and
`repair` revisions to check that a proof edit preserves every program
finding and a data repair removes the expected errors. Run
`python3 -m unittest -v tests.test_callback_boundaries tests.test_helper_scopes tests.test_sequences tests.test_suppressed_diagnostics`
for both modes.

Run `python3 -m tools.literal_study` to compare COR010 against 19 independent
batches with the pinned Lean executable. The [verification record](docs/verification.md)
describes the corpus and declaration checks. Run `python3 -m tools.course_study
/path/to/pl-lean` with a local copy of the revision listed in
[the study manifest](docs/evidence/v1.8-lab.json). It checks each file's digest
before comparing the original with 23 in-memory proof edits. Anvil can
also run Biome, Pyright and ESLint from PATH. The ESLint rules guard against
dynamic code evaluation, HTML sinks and browser storage in the workbench.

Run `python3 -m unittest -v tools.browser_saved` for the saved report
tests. The reader implements the subset of JSON Schema used by the bundled
v1 contract. Exercise both valid and rejected values for any new schema
construct. Include actual earlier exports and verify an offline JSON
download byte for byte. Load standalone HTML in its own document so the
workbench script policy cannot affect that check.

### Compare module headers and compiled declarations

Use a trusted official Lean source checkout at the same revision as the installed
Lean 4.38.0-rc2 toolchain. Keep both outside the project you are assessing.

```sh
root=/path/to/lean4-4.38.0-rc2
python3 -m tools.header_study --trusted-reference "$root"
python3 -m tools.library_study --trusted-reference "$root"
python3 -m tools.semantic_oracle --project --trusted-reference "$root"
```

The header study checks ordered imports and direct links. The library study
checks names and proof membership at independently selected positions in the
installed modules. It also accepts `--report report.json` for a previous
source scan of the same six paths. The project study elaborates a selection
of modules. See the [comparison and limits](docs/verification-continued.md#v19-imports-and-visible-names)
before interpreting the counts.

## Change a rule

1. Define the trigger, severity, confidence and remedy in `lean_assess/rules.py`.
   Keep the existing identifier stable when the meaning is unchanged.
2. Evaluate the rule only on projected program data. Add a positive test, a
   similar negative case, and an invariance test if the rule touches proofs.
3. Regenerate the rule reference with `python3 -m tools.rulebook`, rerun tests
   and inspect all five outputs. Update the schema when adding report fields.
4. Run `anvil quality --scope full` and `anvil security --include-tier1`.
   Resolve findings and record review evidence. Check the optional analyzer
   results for errors or skips before claiming coverage.

## GitHub merge policy

The repository is [up2itnow0822/Lean-Assessment-Tool](https://github.com/up2itnow0822/Lean-Assessment-Tool).
Its [default branch rules](https://github.com/up2itnow0822/Lean-Assessment-Tool/rules)
require a pull request, a successful **build** check from GitHub Actions
(app 15368) and resolved review threads. The rules also prevent deletion
and non-fast-forward updates. The
[branch protection template](.github/branch-protection.json) expresses the
stricter local requirement to review against the latest base. Read the
live rules before each merge. Never weaken a rule or use an admin bypass.

- Fetch the latest base. Confirm that its tip is an ancestor of the reviewed
  revision. If the base advances, recheck ancestry and rerun the checks as needed.
- The project additionally requires **every** check to complete successfully.
  Skipped, neutral, cancelled, stale, pending and absent checks all block
  a merge. Resolve every thread. Ordinary PR comments, individual commit
  comments and nonempty review text must be explicitly marked resolved.
  Outdated or minimized for another reason is insufficient.
- The owner pre-authorized merges subject to these checks. No extra approving
  review count is imposed. The operator supplies the reviewed full Git object
  ID. The helper verifies its match against the PR head and last commit. It
  cannot independently establish that someone read that revision.
- Use the helper from a trusted checkout. It makes read-only GitHub queries and
  follows the full commit list across pages. A changed snapshot, missing
  page, repeated commit or incomplete comment list blocks the merge.
  Other lists above 100 items still require a complete paginated review.
  Never ignore a nonzero result. Recheck the live state immediately before a
  merge and pin the merge to the reviewed head. Never use an admin bypass.

```sh
base=$(gh repo view up2itnow0822/Lean-Assessment-Tool --json defaultBranchRef --jq .defaultBranchRef.name) &&
  git fetch origin "refs/heads/$base" &&
  git merge-base --is-ancestor FETCH_HEAD "$REVIEWED_SHA" &&
  python3 -m tools.merge_gate "$PR_NUMBER" --head "$REVIEWED_SHA"
```

The workflow checks pull requests and explicit `review/**` tags.
It also accepts a manual dispatch. The single `build` job checks the head
commit with a read-only token on a standard Ubuntu runner. It has 60 minutes
for setup, tests and an isolated wheel installation. A timeout, a skipped
test or a missing job blocks the merge. There is no automatic merger.

### First review and history recovery

The initial upload preserved the original Git history through `c089db4`.
GitHub rejected creation of `main` without `build`. The tag `review/initial-1`
alone did not register a workflow. On the first branch push, GitHub made
`build/lean-code-assesser` the default and applied the ruleset to it.
The [first build](https://github.com/up2itnow0822/Lean-Assessment-Tool/actions/runs/51642109330)
was dispatched on the exact uploaded revision. Use the current default
branch reported by GitHub for subsequent pull requests. The gate checks
both the branch name and the base commit against the live default.

Keep the original Git history. The separate bundle restores the development
branch, including its documentation-only root commit. Verify the bundle's
checksum and inspect the restored repository before connecting it to GitHub.

```sh
git clone Lean-Assessment-Tool.bundle restored
git -C restored fsck --full --strict
git -C restored rev-list --max-parents=0 HEAD
git -C restored rev-parse HEAD
```

The root is `9ea8dbc1b6dcad3899cfba51ef26a2ed68a49932`. Compare the tip
with the snapshot verification record. A clone of the bundle has a local file
as its origin. An ordinary pull or push there will not update GitHub.

Local restoration verifies Git objects. GitHub permissions, protection,
workflow results and review resolution must be confirmed on the service.

## Build and roll back

```sh
python -m pip wheel --no-deps --no-index --no-build-isolation --wheel-dir dist .
```

Record the commit and SHA-256 of each artifact. Retain prior wheels, reports,
UAT evidence and Git bundles. Test rollback by installing the retained wheel
in a separate environment and rerunning `lean-assess doctor`. Switch the
invoked executable only after smoke checks pass. There is no database to migrate.

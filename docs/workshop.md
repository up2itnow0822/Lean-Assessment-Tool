# Review a telescope schedule

A camera takes four 30-second exposures. The mount needs seven seconds to
settle **between** exposures. The last frame needs no pause, so the correct
duration is 3 × 7 + 4 × 30 = **141 seconds**. A public display may show the
run number. It must keep the observer's note private.

The [draft](workshop/draft/Night.lean) returns 148 seconds and shows the note.
Both expressions have legal types. This review shows how to look for these
errors, make the requirements executable and interpret the six scores.

## 1. Review the source

Run these commands from the repository root. Choose new output folders
if the names below are already in use. Without an installation, substitute
`python3 -m lean_assess` for `lean-assess`.

```sh
lean-assess docs/workshop/draft --bundle night-before
lean-assess docs/workshop/reviewed --baseline night-before/report.json --fail-on warning --bundle night-after
```

Open `night-before/report.html`. Version 1.21 reports 8 units, 13 findings,
one excluded proof and 8 checks that have **not run**. The score of 93
describes the source signals in this policy. It says nothing about how many
of the eight checks will pass.

| Dimension | Draft | Review decision |
| --- | ---: | --- |
| Correctness | 94 | `COR003` flags `head!` on a queue that can be empty. Return `Option Nat` and handle `none` at each caller. |
| Conciseness | 96 | `CON007` suggests `!locked`. For `CON008`, verify that both arms should divide by 60. Check 59 and 60 seconds. |
| Formatting | 96 | `FMT006` and `FMT007` concern the indentation of `preview` and the four blank lines before it. Keep the body in scope. |
| Security | 92 | `SEC001` identifies an unnecessary `unsafe` declaration. Review the separate disclosure requirement on `publicLabel` below. |
| Clarity | 85 | `CLR001` and `CLR002` point to missing documentation and an inferred public result. Document units and empty inputs. |
| Cohesion | 99 | `COH002` identifies five disconnected groups. Trace what the preview depends on before deciding which operations belong together. |

Use **Scope** to locate the excluded `zeroFrames` theorem. Its proof does
not contribute points. The source scanner does not evaluate assertions,
interpret the word “restricted” as an access rule or infer that the last
pause is wrong.

## 2. Trace a decision

Open `night-after/report.html`. The comparison resolves all 13 observations.
The two folders have the same relative path, `Night.lean`. Using a common
root above both folders would change these paths and the comparison.

1. In **Programs**, search for `preview` and select `Night.preview`.
   Its recorded uses include the type `Night.Observation` as well as
   `duration`, `publicLabel` and `wholeMinutes`.
2. Follow `Night.duration`, then `Night.settlingSeconds`. Read **Referenced by**.
   It leads back to `duration`. The schedule needs one fewer pause than frames.
   In Lean, `Nat` subtraction stops at zero when there are no frames.
3. Use **Back to previous program** twice to restore the original link,
   search and selection. Open `Night.publicLabel` separately. Compare
   [the revised definition](workshop/reviewed/Night.lean) with the draft.

The revised preview also displays whole minutes. Its added timing arguments
and the changed result type of `firstExposure` require caller updates in
a real integration. Check the API even when the score improves.

Try the same files one at a time via **New assessment** in `lean-assess serve`.
Use **Edit at line** to place the cursor at the declaration. **Compare
revision** assesses the working copy. A saved assessment stays read-only.

## 3. Test the requirements with Lean

First read both files. These examples contain synthetic notes. The checks
only evaluate pure expressions. The draft intentionally fails five checks.
Use trusted mode only on code and imports you would build. Lean can execute
project code during elaboration. Use the pinned Lean 4.38.0-rc2 toolchain.

```sh
lean-assess docs/workshop/draft --trusted-lean --fail-on error --bundle night-failing
```

Expect exit code 1 and five `COR011` errors in `night-failing/report.html`.

| Draft lines | What fails |
| --- | --- |
| 37 and 38 | One frame adds 7 seconds instead of 0. Four frames add 28 instead of 21. |
| 39 | The duration includes an extra pause. |
| 42 | Changing only the private note changes the public string. |
| 43 | The complete expected string is `"Run 8"`. The draft appends more text. |

The first privacy check asks whether changing a sample note affects the
result. The second catches a constant but incorrect message. Neither test
can establish confidentiality for every input, destination or log sink.
Review the output boundary as well. Keep real notes out of examples,
excerpts and exported reports.

```sh
lean-assess docs/workshop/reviewed --trusted-lean --fail-on error --bundle night-passing
```

The reviewed program exits 0. It retains all eight checks and adds three
for empty and populated queues and the complete preview. Confirm that all
11 checks were evaluated and inspect any unconfirmed locations. A passing
gate alone cannot establish coverage. See [program checks](assertions.md).

## 4. Separate preferences from requirements

```sh
lean-assess docs/workshop/draft --config docs/workshop/spacing.toml
```

The [example policy](workshop/spacing.toml) ignores only `FMT006` and
`FMT007`. The other 11 source observations remain. Use the same policy for
both sides of a comparison. An ignored rule and a repaired program can
produce different evidence even when the counts look similar.

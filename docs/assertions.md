# Executable assertions

A program can compile and return the wrong result. Lean's `#guard`
evaluates a Boolean and reports an error if the result is false. It
also accepts conditions that Lean can convert to a Boolean, such as
decidable equality between natural numbers.

Save this small example as `Readings.lean`.

```lean
/-- Return the last sample, if present. -/
def latest (samples : List Nat) : Option Nat :=
  samples.head?

#guard latest [] == none
#guard latest [3, 8] == some 8
```

## Review a change

First, inspect the source without executing it.

```sh
lean-assess Readings.lean
```

The report counts one program unit and two checks. The workbench uses
the same source-only assessment. Neither tests the output.

After reviewing and trusting the code, its imports and its environment,
use the compiler on this example. **Trusted Lean can run arbitrary
code.** See the [security policy](../SECURITY.md).

```sh
lean-assess Readings.lean --trusted-lean --bundle before --fail-on error
```

The second check fails at line 6. The implementation returns the first
reading, 3, while the expected value is 8. The command exits with status 1.
Open `before/report.html` offline or use **Open report** on
`before/report.json` in the workbench. Filter by `COR011` and inspect
the reported location. The expression and the original compiler message
can contain private data, so this finding uses fixed text.

Change `samples.head?` to `samples.getLast?` and repeat the assessment.

```sh
lean-assess Readings.lean --trusted-lean --baseline before/report.json --fail-on error
```

The report shows one resolved error. With a baseline, the severity
gate checks new findings. Use a score threshold as well to enforce
a minimum even when an error is retained.

## What counts

- Each recognized `#guard` contributes to the optional `checks` count
  in the JSON summary and its file. Omission in reports from v1.13
  means zero. Older versions did not record the count.
- Trusted mode records at most one **COR011** per failing check. An
  ill-typed data expression can cause several Lean messages. A failed
  check affects correctness, the overall error cap and the selected gate.
  A file containing only checks has no program units and no numeric score.
- Successful checks add no weight, program lines or declarations.
  A hundred checks on the same function cannot dilute its deductions.
  Comparison uses the check's data tokens after proof projection.
- A count alone never certifies that every assertion ran. A proof error
  may prevent evaluation. A surrounding `#guard_msgs` can intentionally
  consume an error. The trusted scan reports program failures visible to
  Lean after command processing. It omits diagnostics in recognized proofs.
- Source mode recognizes standard command syntax. A macro or a custom
  grammar can change the interpretation. A user-defined command can use
  a word that also names a function. The scanner checks up to 256 header
  tokens for a declaration after an ambiguous name. Trusted mode uses the
  command range from Lean's built-in evaluator. `#guard_expr`, tactic
  checks and `#guard_msgs` itself do not count as executable assertions.
- Bounds still apply. For projects that use Lake, use `--trusted-lake`
  only in a trusted, prepared project. See the [assessment guide](guide.md)
  for limits and module selection.

## Source text and locations

The scanner strips one leading UTF-8 byte order mark and reads CRLF
as one newline. It passes the normalized text to Lean. A separate
build of the original file may reject the byte order mark before
an import. Use plain UTF-8 without a mark for files shared with Lake.
Locations count Unicode code points starting at column one.

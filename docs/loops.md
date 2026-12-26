# Which part of the loop needs a value?

A sensor keeps the highest positive reading seen so far. It starts at 1.
Save this program as `Peak.lean` in an empty directory.

```lean
structure Sample where
  value : Nat
  positive : 0 < value

def initial : Sample := ⟨1, by decide⟩

def peak (readings : List Nat) : Nat := Id.run do
  let mut best := initial
  for n in readings do
    if h : 0 < n then
      if best.value < n then
        best := ⟨(by exact sorry), (by exact sorry)⟩
  return best.value
```

## Find the missing number

```sh
lean-assess scan Peak.lean --fail-on error --bundle draft
```

Expect exit status 1. Open `draft/report.html` and select **COR001**.
It points to the first `sorry` on line 12, column 28.

In **Programs**, search for `peak`. Follow **Uses** to `initial` and
then to `Sample`. The type of `best` comes from `initial`. Each update
must still provide a number followed by evidence that it is positive.

## Separate the two edits

1. Replace the first `(by exact sorry)` with `n`. Leave the second
   one alone. Run `lean-assess scan Peak.lean --baseline draft/report.json --fail-on error --bundle counted`.
   Expect a resolved error and exit status 0. Lean can still warn about
   the unfinished proof.
2. The condition `if h : 0 < n` already supplies the evidence. Make
   line 12 read `best := ⟨n, h⟩`. This edit alone should leave the score
   unchanged.
3. Add two checks at the end, starting on line 15.

```lean
#guard peak [0, 3, 8, 5] == 8
#guard peak [] == 1
```

## Check the result

After reviewing this example, run
`lean-assess scan Peak.lean --trusted-lean --fail-on error --bundle checked`.
Both checks should pass. Change the first expectation to 5 and rerun
with `--bundle wrong`. Look for **COR011** on line 15. The last
reading is 5, but the largest was 8. Source review counts both checks
without executing them.

To try a different update, change line 12 to `best ← pure ⟨n, h⟩` and
restore the first expectation to 8. Both checks should pass again.
The scanner recognizes the standard `pure` here. A local function with
that spelling may change the record type.

[More examples with record fields](record-inputs.md) · [Reading the scores](guide.md#understand-the-scores)

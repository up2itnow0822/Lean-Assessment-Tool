# Repair the dispatch example

Use this exercise after reading the [six scores](guide.md#how-to-use-a-score-of-91).
A style change can resolve a finding without moving the rounded score.
Here we will fix all nine findings and then deliberately introduce a
behavioral mistake that a source review cannot detect.

## Review a fresh copy

In the workbench choose **New assessment** and **Choose project
folder**. Select the kit's `examples` folder, check both paths and
choose **Assess code**. You should see 91, three warnings and six
information items.

Select **Redundant Boolean branch**, then **Edit at line 9**.
In `Dispatch/Review.lean` replace everything from `def first` up to,
but excluding, `theorem active_proof` with the following block. Keep
the import, namespace, proof and final `end Dispatch` intact.

```lean
/-- Use the first shipping label, or the caller's fallback for an empty queue. -/
def first (queue : List String) (fallback : String) : String :=
  queue.headD fallback

/-- Keep the selected delivery status unchanged. -/
def active (flag : Bool) : Bool :=
  flag

/-- Encode an active delivery as 1 and an inactive delivery as 0. -/
def asNumber (flag : Bool) : Nat :=
  if flag then 1 else 0

/-- Render the parcel count as decimal digits. -/
def stamp (n : Nat) : String :=
  toString n

#guard first [] "pending" == "pending"
#guard first ["a", "b"] "pending" == "a"
#guard active true
#guard !(active false)
#guard asNumber false == 0
#guard asNumber true == 1
#guard stamp 42 == "42"
```

Choose **Compare revision**. All nine findings should move to
**Resolved** in the change summary. Each dimension reaches 100.
**Scope** shows two excluded proofs. The seven `#guard` commands are
counted separately from the six program units. The browser reads
the checks without running them.

**What changed for callers?** The function `first` now takes a fallback
argument. A caller that used `first queue` needs to supply a value for an
empty queue, for example `first queue "pending"`. If no fallback is
appropriate, use `nextLabel` from [Queue.lean](../examples/Dispatch/Queue.lean)
and handle `none`. The example assumes that `true` represents one and
`false` represents zero. Check that requirement before changing an API.

## Run the checks on the trusted example

Choose **Export** and download the two Lean files under **Working copy**.
Inspect the ZIP and extract it into a fresh `fixed` directory inside your
kit. Keep the original example intact. The files should be
`fixed/Dispatch/Queue.lean` and `fixed/Dispatch/Review.lean`.

Run these commands from the kit directory with Python 3.11 or newer.
Use a fresh output directory for each bundle.

```sh
python3 -m lean_assess examples --bundle original-review
python3 -m lean_assess fixed --baseline original-review/report.json --bundle fixed-review
```

For this trusted example, with Lean 4.38.0-rc2 available, check the
program and its assertions. The compiler can run source and imported
code. Use source review for submissions you do not trust.

```sh
python3 -m lean_assess fixed --trusted-lean --fail-on error --bundle checked-review
```

Expect seven checks and no findings. The two proofs stay outside the
score. A successful check covers its particular inputs.

## Can a score of 100 hide a wrong answer?

In a separate copy named `mistake`, change `then 1 else 0` to
`then 1 else 2`. Keep the assertion `#guard asNumber false == 0`
unchanged. Repeat the two reviews with the same error gate.

```sh
python3 -m lean_assess mistake --fail-on error --bundle source-mistake
python3 -m lean_assess mistake --trusted-lean --fail-on error --bundle checked-mistake
```

| Review | Score | Checks in scope | Result |
| --- | ---: | ---: | --- |
| Source | 100 | 7 | Exit 0. The code has no detected static issues. |
| Trusted Lean | 69 | 7 | Exit 1. `COR011` points to the assertion on line 25 if the spacing above is preserved. |

The false case now returns two. Lean evaluates the assertion and
rejects it. Restore zero and run the trusted review in a new directory.
In real work, include tests for boundary conditions and for the
behavior the caller relies on, even when all six scores are high.

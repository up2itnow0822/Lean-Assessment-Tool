# Which three blanks affect the trip?

The six blanks below all say `sorry`. Three supply numbers and three
supply proofs. Use the report to find the program inputs, repair them
and check whether the assessment changes.

## Make the first report

Save this as `Trip.lean` in a fresh folder.

```lean
abbrev Meter := Nat → Nat
def Meter.days (_ : Meter) (_ok : True) (n : Nat) := n + 30
def Nat.days (distance n : Nat) (_ok : True) := distance + n

def duration (m : Meter) : Nat :=
  let distance := m 5
  (id distance).days (by exact sorry) (by exact sorry)

def charge (m : Meter) (fee : Nat := 2) (n : Nat) (_ok : True) :=
  fee + m n

def cost (m : Meter) : Nat :=
  let prices := (some m).map (fun f => charge f 4)
  (prices.map (fun f => f (by exact sorry) (by exact sorry))).getD 0

def capacity (_paid : True) (count : Nat) := count + 1
inductive Booking where
  | reserved (seat : Fin (capacity (by exact sorry) (by exact sorry)))
  | waiting
```

Run this command in that folder.

```sh
lean-assess scan Trip.lean --fail-on error --bundle before
```

Exit status 1 means the error gate failed. Open `before/report.html`
locally and choose **Programs**. Look up the following declarations.
Each has one `COR001` error. Columns start at one and count Unicode
characters, so the `→` in a signature counts as one character.

| Declaration | Line | Column | Which number is missing |
| --- | ---: | ---: | --- |
| `duration` | 7 | 32 | The first blank supplies the extra days. `m 5` returned a `Nat`. **Uses** includes `Nat.days`. Calling the method directly on `m` would select `Meter.days` and reverse the two inputs. |
| `cost` | 14 | 37 | The first blank supplies `n`. The earlier call `charge f 4` already supplied the fee, overriding the default of 2. |
| `Booking` | 18 | 63 | The second blank supplies the seat count. It sets the bound of `Fin`. A missing number can affect the program even when it appears inside a type. |

## Repair the numbers

Change only the three indicated occurrences of `(by exact sorry)` to
`6`. These are the three edited lines.

```text
(id distance).days 6 (by exact sorry)
(prices.map (fun f => f 6 (by exact sorry))).getD 0
| reserved (seat : Fin (capacity (by exact sorry) 6))
```

```sh
lean-assess scan Trip.lean --fail-on error --baseline before/report.json --bundle after
```

The gate passes with exit status 0. The comparison shows all three errors
as resolved. Lean can still warn about the remaining proof obligations.

## Check the results

For this example, replace each remaining `(by exact sorry)` with
`True.intro`. Append the three checks below to the file.

```lean
#guard duration id == 11
#guard cost id == 10
#guard capacity True.intro 6 == 7
```

Only run the following command on the trusted example. The default
source reader counts checks. Trusted mode invokes Lean to run them and
can execute code in the file or its imports.

```sh
lean-assess scan Trip.lean --trusted-lean --fail-on error --bundle checked
```

The trusted report should show three checks and a passing error gate.
For comparisons, use a baseline made in the same mode.

[Return to the Programs guide](programs.md)

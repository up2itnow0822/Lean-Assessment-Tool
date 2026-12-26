# Which fare will the program use?

A weekend offer contains a pricing function. A meter adjusts a fare
before charging it. A ticket stores a seat in one of ten rows. Each of
these three calculations has a missing number and an unfinished proof.
Use **Programs** to tell the two blanks apart.

Save this example as `Ride.lean` in a new folder.

```lean
abbrev Fare := True → Nat → Nat
def adult : Fare := fun _ miles => 2 * miles
def offer (_day : Nat) : Option Fare := some adult
def price : Nat :=
  ((offer 3).map (fun f => f (by exact sorry) (by exact sorry))).getD 0

abbrev Meter := Nat → Nat
def Meter.raiseBy (m : Meter) (k : Nat) : Meter := fun n => m n + k
def Meter.addFare (m : Meter) (_ok : True) (n : Nat) := m n
def Nat.addFare (base n : Nat) (_ok : True) := base + n
def total (m : Meter) : Nat :=
  (m.raiseBy 2 3).addFare (by exact sorry) (by exact sorry)

structure Seat where
  row : Fin 10
def seatNumber (s : Seat) := s.row.val + 1
def reserved : Nat := seatNumber ⟨⟨(by exact sorry), (by exact sorry)⟩⟩
```

```sh
lean-assess scan Ride.lean --fail-on error --bundle before
```

Expect exit status 1. Open `before/report.html` and choose **Programs**.
Search for `total` and follow **Uses**. Which `addFare` did Lean select?
Compare the two definitions and check all three errors against the table.
Lines and columns start at one. Each location points to the `s` of `sorry`.

| Program | Location | How to read the call |
| --- | --- | --- |
| `price` | 5:57 | Follow `offer` to `Fare`. The callback `f` expects a proof first and the distance second. |
| `total` | 12:37 | `m.raiseBy 2` returns a meter. Giving it `3` produces a `Nat`. The link goes to `Nat.addFare`, which takes the extra fare before the proof. |
| `reserved` | 17:46 | The outer brackets construct a `Seat`. The inner pair constructs its `Fin 10` field. The first entry is the zero-based row and the second establishes that it fits. |

## Enter the three numbers

Use four miles, an extra fare of four and row index four. Replace the
entire `(by exact sorry)` at each listed position with `4`. The three
changed lines should read as follows, with the original indentation.

```text
  ((offer 3).map (fun f => f (by exact sorry) 4)).getD 0
  (m.raiseBy 2 3).addFare 4 (by exact sorry)
def reserved : Nat := seatNumber ⟨⟨4, (by exact sorry)⟩⟩
```

```sh
lean-assess scan Ride.lean --fail-on error --baseline before/report.json --bundle after
```

Expect exit status 0. In `after/report.html`, the comparison should
show three resolved `COR001` errors. The remaining proofs still need
work before you can rely on this Lean code.

## Check the fare and seat

For this example, replace each remaining `(by exact sorry)` with
`(by decide)`. Append these checks.

```lean
#guard price == 8
#guard total id == 9
#guard reserved == 5
```

Run the next command only for files and imports you trust. It invokes
Lean, which can execute code. The default scan counts the checks
without executing them.

```sh
lean-assess scan Ride.lean --trusted-lean --fail-on error --bundle checked
```

The checked report should show all three checks and a passing error
gate. To see a failing check, change `reserved == 5` to `reserved == 4`
and repeat the trusted scan with a fresh output folder. Row index four
is the fifth row.

[Return to Programs](programs.md)

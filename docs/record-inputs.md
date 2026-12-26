# Which blank changes the parcel count?

A delivery stores a parcel count before its proof. A receipt stores the
proof first. The order matters when both blanks look identical.
For a mutable value, try [tracking the highest reading in a loop](loops.md).

Save the following program as `Shift.lean` in an empty directory.

```lean
structure Delivery where
  parcels : Nat
  ready : True

structure Receipt where
  signed : True
  count : Nat

def record (d : Delivery) : Receipt := ⟨d.ready, d.parcels⟩

def manifest (early : Bool) : Receipt :=
  record (if early then ⟨(by exact sorry), (by exact sorry)⟩ else ⟨3, True.intro⟩)
```

```sh
lean-assess scan Shift.lean --fail-on error --bundle draft
```

Expect exit status 1. In `draft/report.html`, find **COR001** in
`manifest`. It points to line 12, column 36, the first `sorry`. Open
**Programs**, search for `manifest` and follow **Uses** to `record`.

1. The result of `manifest` is a `Receipt`.
2. The conditional supplies the input to `record`. Both branches must
   produce a `Delivery`.
3. The first field of `Delivery` is `parcels : Nat`. A number belongs in
   the first blank. The second field is evidence of `True`.

Replace `⟨(by exact sorry), (by exact sorry)⟩` with
`⟨5, (by exact sorry)⟩` and leave the rest of the file unchanged.

```sh
lean-assess scan Shift.lean --baseline draft/report.json --fail-on error --bundle counted
```

The error gate passes. The comparison marks the missing program value as
resolved. Lean can still warn about the unfinished proof.

## Check both branches

Replace the remaining `(by exact sorry)` with `True.intro` and append
these checks to the file.

```lean
#guard (manifest true).count == 5
#guard (manifest false).count == 3
```

The following command runs Lean. Use it only for code, dependencies and
a toolchain you trust.

```sh
lean-assess scan Shift.lean --trusted-lean --fail-on error --bundle checked
```

Both checks pass. Change the expected early count from 5 to 6 in the
first check and repeat the trusted scan with `--bundle wrong-count`.
Expect **COR011** on line 13. A source-only scan can locate both checks.
It never runs them.

## Store a delivery for later

Start a fresh file with the `Delivery` structure above. Add this line.

    def pending : Option Delivery := .some ⟨(by exact sorry), (by exact sorry)⟩

Scan the file and inspect `pending`. The first blank is still a parcel
count. Replacing `.some` with `Option.some` should leave the error on
that same blank. Replace the pair of blanks with `⟨5, True.intro⟩`.
Append `#guard (pending.map Delivery.parcels).getD 0 == 5` and run
the trusted check on your own example. It checks what a caller receives
after opening the option.

## Where does a saved lookup get its amount?

A ledger is empty. The fallback supplies the charge, and the first rate
doubles it. Save these lines in a new file named `Invoice.lean`.

```lean
structure Charge where
  authorized : True
  amount : Nat

def ledger : Array Charge := #[]

abbrev Rate := True → Nat → Nat
def doubleFee : Rate := fun _ amount => 2 * amount
def rates : List Rate := [doubleFee]

def due : Nat :=
  let claim := ⟨(by exact sorry), (by exact sorry)⟩
  let lookup := ledger.getD (v₀ := claim)
  let price := rates[0]'(by decide)
  price (by exact sorry) (lookup 0).amount
```

```sh
lean-assess scan Invoice.lean --fail-on error --bundle missing
```

There are three blanks and **one missing number**. In `missing/report.html`,
open **Programs** and find `due`. Follow the reference to `ledger`. Its
element type is `Charge`. That fixes the order of the fields in `claim`,
even though `lookup` receives the fallback before its index. **COR001**
points to the second `sorry` on line 12, column 45.

The first blank is the authorization proof. The third is a proof for
the selected rate. Replace only the second `(by exact sorry)` with `9`.

```sh
lean-assess scan Invoice.lean --baseline missing/report.json --fail-on error --bundle priced
```

The comparison shows one resolved error. Both proof blanks remain.
Now replace both with `True.intro`. After `due`, add a blank line and
then `#guard due == 18`. On a trusted copy, run

```sh
lean-assess scan Invoice.lean --trusted-lean --fail-on error --bundle total
```

Lean confirms the total. Try `#guard due == 9` with `--bundle wrong`.
A source scan counts that check. Trusted mode reports **COR011** because
the rate doubles the amount. You can see which rate applies by following
`due` → `rates` → `doubleFee`.

## Which half of this receipt affects the price?

Save this example as `Signed.lean`. A `PProd` can hold a proof on
either side. Here `line.fst` certifies the receipt and `line.snd`
supplies the amount. Lean also spells this type `True ×' Nat`.
The apostrophe matters. Both fields of an ordinary `×` are data.

```lean
theorem signReceipt (w : True) : True := w
def price (amount : Nat) (_ : True) := amount

def due : Nat :=
  let approved := by
    let _reviewCopy := 91
    exact sorry
  let line : PProd True Nat := ⟨signReceipt approved, by exact sorry⟩
  price line.snd line.fst
```

Run `lean-assess scan Signed.lean --fail-on error --bundle missing`
in a fresh directory. Open `missing/report.html` and select **due**.
**Uses** lists `price`. **COR001** points to line 8, column 64.
The earlier `sorry` belongs to the approval. Changing the proof
leaves the score unchanged.

Replace `exact sorry` on line 7 with `exact True.intro` and
`by exact sorry` on line 8 with `7`. Add `#guard due == 7`
on line 10. Run
`lean-assess scan Signed.lean --baseline missing/report.json --fail-on error --bundle repaired`.
The comparison should show one resolved error. To execute the check
after reviewing this example, run
`lean-assess scan Signed.lean --trusted-lean --fail-on error --bundle totals`.
As a control, change the expectation to `#guard due == 8` and use
`--bundle wrong`. Only the trusted run evaluates the guard.

## Which charge is missing from a split bill?

Save this as `Basket.lean`. The whole bill has two lists. The first
part has one. Each has a method named `due`, with the fee and approval
in opposite positions.

```lean
def splitBill (cost extra : Nat) : List Nat × List Nat := ([cost], [extra])

def Prod.due (parts : List Nat × List Nat) (fee : Nat) (_ok : True) :=
  parts.1.sum + parts.2.sum + fee

def List.due (costs : List Nat) (_ok : True) (fee : Nat) :=
  costs.sum + fee

def bill := splitBill 8 2
def total := bill.due (by exact sorry) (by exact sorry)
def firstOnly := bill.1.due (by exact sorry) (by exact sorry)
```

Run `lean-assess scan Basket.lean --fail-on error --bundle missing`
in a fresh directory. In **Programs**, open **total**. Its **Uses**
link goes to `Prod.due` because `splitBill` returns a pair. The fee is
the first argument after the dot call. The missing value is at line 10,
column 33. Now open **firstOnly**. Following `bill.1` selects `List.due`.
Its fee is the last argument, at line 11, column 56. The other two
`sorry` terms supply approvals. They have no effect on the score.

Replace the last two definitions with these lines.

```lean
def total := bill.due 3 True.intro
def firstOnly := bill.1.due True.intro 3

#guard total == 13
#guard firstOnly == 11
```

Run `lean-assess scan Basket.lean --baseline missing/report.json --fail-on error --bundle repaired`.
Both errors should appear as resolved. A source scan counts the two
checks. To execute them on this example you have reviewed, run
`lean-assess scan Basket.lean --trusted-lean --fail-on error --bundle totals`.
Change the second expectation to `#guard firstOnly == 13` and use
`--bundle wrong`. Lean reports the mistake on the second check because
the first list excludes the extra 2.

[Return to the Programs guide](programs.md) · [How scoring works](guide.md#understand-the-scores)

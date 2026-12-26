# Which blank changes the parcel count?

A delivery stores a parcel count before its proof. A receipt stores the
proof first. The order matters when both blanks look identical.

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

[Return to the Programs guide](programs.md) · [How scoring works](guide.md#understand-the-scores)

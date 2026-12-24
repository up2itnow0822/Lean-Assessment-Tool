# Review a suggested simplification

Start at the highlighted `if` or `bif`. Read the test and both results before
making an edit. When the branch spans several lines, **Edit at line**
selects the start of the expression. Two nested branches can each have
a finding, even on the same line.

## A Boolean result

```lean
/-- Report whether the print job is over its limit. -/
def overLimit (pages limit : Nat) : Bool :=
  if pages > limit
  then true
  else false

#guard overLimit 6 5
#guard !overLimit 5 5
#guard !overLimit 4 5
```

**CON001** applies when the arms return the Boolean constructors in
this order. The comparison `pages > limit` is a proposition. Make its
decision explicit by replacing the three lines after `:=` with
`decide (pages > limit)`. If the test already returns a `Bool`, such
as `pages == 0`, return that expression directly. Keep the checks
for the boundary and both sides.

In `if (bif rush then true else false) then 50 else 30`, only
the inner `bif` returns Boolean values. Replace that expression
with `rush` and keep the prices. Each conditional counts as a
decision for the clarity limit.

## The same result on each side

**CON005** calls attention to an ordinary conditional whose two arms
have the same single value. Sometimes a missing case is the real
problem. For example, if duplex printing should change the price,
`if duplex then price else price` needs a calculation for duplex
jobs. Removing the branch can leave an unused argument.

```lean
def charge : StateM Nat Nat := pure 9

def countedCharge : StateM Nat Nat := do
  if (← modifyGet fun n => (n == 0, n + 1))
  then charge
  else charge

#guard (countedCharge.run 2).1 == 9
#guard (countedCharge.run 2).2 == 3
#guard (charge.run 2).2 == 2
```

The test updates the state. Deleting it would lose the counter
increment. The scanner skips visible nested actions, known traces,
partial operations and branch binders. In a `do` block, a semicolon
can continue the second arm. For example, `if early then tick else
tick; tick` can run `tick` twice when `early` is false. The scanner
leaves such a sequence alone. It cannot prove an arbitrary
test is safe to discard. Even a pure test can change when a definition
reduces, as in Lean's [`Nat.eager`](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Init/WF.lean#L560-L565).

## A name with two meanings

```lean
def original (n : Nat) : Nat := id n
def badge (id : Nat → Nat) (n : Nat) : Nat := id n

#guard original 7 == 7
#guard badge (· + 100) 7 == 107
```

**CON006** applies to `original`. The parameter of `badge` names a
function supplied by its caller. Returning `n` there would change the
answer. Variable names can also shadow `true` and `false`.

## Before accepting an edit

Use **Compare revision** to inspect other changes, including unused
parameters. Keep the original and check the return type, observable
effects and resulting values. Re-run the project's checks only in an
environment where you trust all its code. The browser never executes
the checks. The trusted CLI may run arbitrary Lean code.

These are source-level suggestions. The trusted path can resolve names
with Lean. Neither mode establishes equivalence after an edit. The
source scan has limited information about unavailable imports,
overloads, custom syntax and generated declarations.

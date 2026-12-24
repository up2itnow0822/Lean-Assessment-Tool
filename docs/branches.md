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

## Returning a function and calling it

```lean
def reader (read : True → Nat) : True → Nat :=
  let next := read
  next

def value (read : True → Nat) : Nat :=
  let next := read
  next True.intro

#guard reader (fun _ => 4) True.intro == 4
#guard value (fun _ => 4) == 4
```

**CON002** applies to `reader`. It can return `read` directly.
The final line in `value` calls the function. The proof argument
doesn't count toward its score, but the call still has to supply
that argument to produce a number. Write `read True.intro` if
you remove this binding.

## Inputs and return values

```lean
def index (p : Nat × Nat) : Fin 8 :=
  ⟨p.2 % 8, Nat.mod_lt _ (by decide)⟩

def selectIndex (flag : Bool) : Fin 8 :=
  index <| if flag then ⟨1, 4⟩ else ⟨2, 5⟩

#guard (selectIndex true).val == 4
#guard (selectIndex false).val == 5
```

Both fields passed to `index` contain data. Replacing either `4` or
`5` with `sorry` leaves a missing number and triggers **COR001**.
Inside `index`, the second field proves the remainder is below eight.
Changing the proof alone should preserve the score. For a pair
assembled with `constructor`, a step shared by several goals stays
visible if any goal requires a value.

## A negation or a repeated calculation

In the [telescope review](workshop.md), **CON007** marks
`if locked then false else true`. For `locked : Bool`, try `!locked`.
For a decidable proposition `p`, use `!(decide p)`. Test both outcomes.

**CON008** marks `if seconds == 0 then seconds / 60 else seconds / 60`.
A copy error and an unnecessary condition look alike here. Confirm
the units and rounding rule. If one branch should round up, removing
the condition would preserve a bug. Keep effectful tests and consider
which overloaded operations Lean selects in the new expression.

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

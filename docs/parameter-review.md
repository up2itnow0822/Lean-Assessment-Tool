# Reviewing a parameter with CLR006

Only trusted reviews can make this observation. Lean can execute source and
imported code while checking it. Use the default source mode for unfamiliar
projects. It counts parameters without claiming that any are unused.

Consider two small functions.

```lean
def newest (first last : Nat) : Nat := by assumption

def reset (load : Nat) : Nat :=
  let load := 4
  load + 1
```

With Lean 4.38.0-rc2, `newest 5 8` returns 8. The tactic picks the last local
value of the requested type. Only `first` receives a finding. Both `reset 1`
and `reset 7` return 5. The local binding hides the input, so the parameter
receives a finding even though the spelling occurs twice more. Changing the
binding to `let load := load + 4` uses the input.

## What to do with a finding

1. Check the intended behavior with two distinct inputs. A parameter that
   should affect the result may reveal a missing computation or a typo.
2. Check the public signature, named callers and any dependent proofs.
   A parameter used only by a proof can still be necessary. Removing it
   can break clients. Keep it when the interface requires it.
3. If the omission is deliberate, a leading underscore documents that
   choice. Check named calls before renaming a parameter. An explicit
   [policy](guide.md) can also suppress CLR006 for the review.
4. Rebuild with Lean, run the program tests and compare against a baseline.

## Reading the evidence

The bridge associates the source binder with Lean's local variable identity
in the elaborated function body. Other bindings, named arguments and field
labels can have the same text. It follows implicit uses and inspects local
recursive helpers before counting compiler-generated captures. It skips
terms and local bindings that establish propositions.

When a program uses `match`, `cases` or `induction` on a proof, Lean may
insert extra arguments that name inputs just to describe that proof. The
bridge follows the resulting computation, including the branch bodies,
the result type and later arguments. For example, a branch returning the
input counts as a use. A branch returning a constant after an induction
on a proof about the input need not use the input at all.

An input can also be used in a later parameter type, a default argument or
the result type. For example, `(x : Nat) (y : Nat := ‹Nat›)` uses `x` in
the stored default. A tactic default `(y : Nat := by assumption)` runs at
the call site and may choose a value from the caller's own context.

The check covers named, explicit data parameters in parenthesized groups
when the compiler supplies matching binder, declaration type and body data.
It defers on unmatched occurrences, incomplete or rejected program bodies
and separate `extern` or `implemented_by` implementations. Such boundaries
can still produce SEC003. The rule does not test whether a value changes a
specific runtime result. An expression such as `x - x` uses `x`.

[Regression tests](../tests/test_parameter_usage.py) exercise real Lean
execution, compiler recovery, proof edits, Unicode and repeated names.

## Why a strict build can differ

Lean can promote warnings to errors with `set_option warningAsError true`.
Its unused-variable and declaration-wide placeholder messages can change
when only a proof changes. The assessor replaces both messages with CLR006
and COR001 on the program, including under that option. It keeps separate
type errors and unsolved program goals. Run the project's own build to
check whether its warning policy is satisfied.

A visible program placeholder gets a location on its token. If a custom
term introduces a placeholder during elaboration and there is no more
specific observation, a compiler finding points to the declaration. A
placeholder in a proof obligation stays excluded. A callback parameter
such as `(send : limit = limit → Nat)` still depends on `limit` because
the proposition is part of its type. Inspecting that type does not assess
the proof passed to the callback.

Lean stores an ordinary field default as a separate definition. The
assessor checks those definitions for structures and classes, even if
there are no uses of the structure yet. It attributes an overridden
default to the child and an inherited default to its original declaration.
Call-site tactics are checked only when Lean elaborates their result.

For example, consider this record and two uses.

```lean
structure JobCount where
  count : Nat := by exact sorry
  valid : count = count := sorry

def initial : JobCount := {}
def specified : JobCount := { count := 4 }
```

Both modes report the unfinished data default. Trusted mode also finds
the generated data hole in `initial`. Lean runs that tactic when it fills
the omitted field. The additional finding lets a regression gate catch
a new use of an existing unfinished default. `specified` supplies the data
explicitly. Neither review charges for the proof in `valid`. When an error
points at a declaration without a visible placeholder, inspect its defaults
and the result of `#print` in a trusted development environment.

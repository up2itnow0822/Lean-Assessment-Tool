# Why an operation was flagged

A warning points to a **reference**. The tool cannot tell from the reference
alone whether any action ran. Follow the call chain, inspect its inputs and
check how the caller handles failure. A function can cross a review boundary
even when it is passed as a value.

## Find the declaration

Save this as `Jobs.lean`. The example stores a function without running it.

```lean
open IO.Process renaming run → launch
def selected := launch
def total (launch : Nat) := launch + 1
```

Run `lean-assess Jobs.lean --fail-on warning`. **SEC004** points to
`launch` in the second line. Its explanation identifies `IO.Process.run`.
The `launch` on the third line is a number. It does not trigger that
warning. An exit status of 1 means the review gate
failed. The other findings may include advice about documentation.

On a trusted file, `lean-assess Jobs.lean --trusted-lean` can confirm
the identity with Lean. Analyzing trusted input can run arbitrary code.
For unfamiliar programs use the default command or the browser workbench.

## Follow the evidence

* **Source** means the scanner used the text, selected project declarations
  and packaged library metadata. It recognizes full and root-qualified names,
  open namespaces, supported renamings and exported aliases. An
  `open … in` applies to the next command or to the expression that
  follows it. For instance, `def selected := open IO.Process in run`
  points to the use of `run`. A name in a renaming clause alone is
  not a reference. The scanner checks for nearer bindings before
  interpreting a name as a library operation.
* **Compiler** on an operation means Lean resolved the identifier at that
  source range to the reported declaration. One token receives at most
  one such finding. A local identifier can rule out a library match.
  Proof terms stay outside the assessment. Syntax such as `sorry`,
  `panic!` or an unchecked `xs[i]!` can still produce source evidence
  in the same report.
* A **partial access** warning is a reason to check the data invariant.
  For a list, consider `xs.head?` or provide a fallback with
  `xs.headD fallback`. The compiler can confirm the identity of
  `List.head!`. It does not establish that the list is empty. The scanner
  also recognizes common suffixes such as `get!` on an unknown receiver.
  That convention is a medium-confidence signal.

For example, given `structure Parcel where head! : Nat`, reading
`p.head!` or `(p : Parcel).head!` is an ordinary field access. If a
local function introduces a new `p : List Nat`, then `p.head!` in that
function refers to a partial list operation. Giving the receiver an
explicit type helps the offline scanner tell these cases apart.

## Read the limits

The scanner does not compute all possible runtime targets. A function
returned by a higher-order argument, a local notation or a macro can obscure
the operation. An ordinary declaration such as `def selected := launch`
is checked at the original reference. Calls through the new definition
do not each inherit the finding. Name resolution may be incomplete if a
source file, a dependency or compiler information is missing. For example,
a typed local and an inferred receiver can have different source evidence.
Some compatibility spellings from other Lean versions are recognized
only when written out.

For projects with several source roots, choose the
[project layout](guide.md#source-directories) before comparing results.
When changing analyzer versions, establish a fresh baseline on the
same project revision. Inspect the proof ranges along with the warning list.
Use [function inputs](function-inputs.md) to check how an imported method
separates values from evidence.

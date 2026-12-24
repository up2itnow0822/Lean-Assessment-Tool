# Review code in a file that contains a Verso document

Which `sorry` needs a value? Save this example as `Arrival.lean`.

````lean
import Verso.Doc.Concrete
open Verso.Doc
open scoped Verso.Doc.Concrete

/-- A note for the arrivals board. -/
def arrival := verso (.none) "Arrivals"
::::
A sample for the guide.

```
def exampleTime : Nat := sorry
```
::::

theorem note : True := by sorry

/-- Minutes until arrival. -/
def minutes : Nat := sorry
````

Run `lean-assess scan Arrival.lean --fail-on error`. Source review needs
no Verso installation. You should see one `COR001` on `minutes`. The code
example inside `arrival` is printed text. The theorem supplies a proof.
Neither contributes a missing value. Replacing only the last `sorry` with
`5` clears the error. The progress of a document example has no bearing
on whether the program is finished.

In the browser, choose **Scope** and expand the file. **Unclassified or
document starts** lists line 6. The proof appears separately. In JSON the
start lines are in `files[].unknown_commands`. They can also represent
unsupported syntax, so inspect those lines before relying on coverage.

## Where assessment resumes

| Form | End of the body |
| --- | --- |
| `#doc (.none) "Title" =>` as a command or value | End of the file |
| `#docs (.none) page "Title" :=` followed by `:::::::` | Next raw closing line with seven colons |
| `verso (.none) "Title"` or `verso "Title"` followed by a fence | Matching close with the same three to eleven colons |

Start a closing fence at the first non-space position on its line. A
shorter directive can appear inside a wider fence. A balanced backtick
block in a `verso` term can quote a closing line. In a list or block quote,
align the closing backticks with the opening backticks. A `#docs` command looks
for its raw end delimiter first. Text after that delimiter returns to Lean,
even on the same line. For instance a comma and a second value in a pair
still belong to the program.

A local `open Nat in` or `set_option pp.all true in` can introduce a
document as an expression inside a definition. When it introduces a
document command, the preceding definition stays separate. This also
applies to ordinary Lean declarations. For example, `open Nat in`
before `def next := succ 1` introduces the new definition. It
contributes no lines to the previous function. By contrast, in
`def next := open Nat in succ 1` the local namespace is part of
the value. Names such as `constant` can be ordinary operands here.

A `let` or `have` expression still needs its result. Put the document
after a semicolon or a line break. For example, the `sorry` below is in
the genre expression, so it belongs to `page`. Replacing it with `0`
clears `COR001`. The word `sorry` in the paragraph has no effect.

```lean
def page : VersoDoc .none := let _tag := 1
#doc (let _index : Nat := sorry; Genre.none) "Title" =>
A page about sorry.
```

Lean 4.38 expects a semicolon or a line break after the initializer.
If you type `let n := 1 in #doc …`, the source scanner keeps checking
the genre while you edit. Lean can still reject the separator.

As with other changes to a declaration boundary, an old report may
have counted different lines or included the wrapper in a match.
Review the two locations before acting on a baseline difference.

The scanner retains the enclosing definition, its genre expression and
the code after a bounded document. It skips duplicate-body and possible
move suggestions for units with omitted document contents. It also skips
the identical-branches suggestion when either result is a quotation
containing a document. Two pages can have the same header and different
text, even when their remaining tokens agree.

## Limits and trust

These are syntax conventions. The scanner cannot tell whether a project
has activated the corresponding extension. A custom grammar using the
same spelling can be mistaken for Verso. Header recognition looks back
up to 256 tokens for the opening parenthesis of a genre. Incomplete or
mismatched fences can expose prose as code. Check the delimiters first
if an example appears as a finding. The terminal form consumes the rest
of the file, so use a bounded form to put Lean code after a document.

While you type, an unfinished genre or a missing closing quote can
otherwise swallow the next declaration. If the scanner reaches the end
without finding the end of a title string, it resumes scanning on the
next line. It can make this recovery once per file. Inside an unclosed
group around a document, start the next declaration or its attributes
in the first column. A closed multiline string takes priority. After a syntax error, confirm the reported ranges before
relying on the score.

Only use [trusted compiler review](guide.md) for a project you would
build. Lean can run extensions, imports and document examples. Messages
located in a recognized body are excluded, but an error attached to a
surrounding program can still quote its input. Keep reports private.

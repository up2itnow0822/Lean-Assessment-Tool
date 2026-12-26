# Change log

## 1.21.0 — 2026-12-26

- Use **Programs** to search the entire report by declaration or path.
  Filter by visibility, trace direct local references in either direction
  and return to the same link. Open a declaration in a live working copy.
  Saved JSON and standalone reports remain read-only.
- Check numbers used in finite bounds, including named arguments and
  callbacks. Keep proofs out of the report when a branch chooses a
  function with different parameter names. Respect declaration order
  and leave a method unresolved when its receiver has duplicate definitions.
- Keep the right input in view after a function is stored in a vector,
  copied inside a callback or changed by a map. The [delivery example](docs/programs.md#which-value-is-missing-after-a-map)
  shows how to locate a missing distance when the input order changes.
- Distinguish a method on a function from a method on its result.
  Track the arguments that remain after an explicit fee replaces a
  default. Check inputs in constructor fields, including the numbers
  that set a finite bound. Try [the trip exercise](docs/function-results.md).
- Trace a function inside a returned list, option, array or vector.
  Follow nested calls and distinguish the row number in a `Fin` field
  from its proof. Keep field labels and proof-only references out of
  **Uses**. Try [the fare and seat exercise](docs/returned-collections.md).
- Keep the right field order in [branches and record updates](docs/record-inputs.md).
  Resolve inherited names before global declarations. Recognize subtypes
  whose first field is itself a proof. Preserve function inputs through
  standard appends, empty alternatives and grouped method calls.
  Keep amounts visible when a method takes a default proof. Distinguish
  local versions of `List.map` from the standard operation in a pipeline.
- Trace [the amount on a signed receipt](docs/record-inputs.md#which-half-of-this-receipt-affects-the-price)
  through a named field or a saved projection. Keep the fee visible
  when an approval passes through a theorem or a local helper. Preserve
  the selected method when a qualified type appears inside a sum.
  [Find a missing measurement in a loop](docs/loops.md), including
  updates that use `← pure`. Keep field order through an optional lookup
  even when both fields contain records.
- Keep a nested `match` separate from the calculation that uses its
  result. A branch returning a number through `exact show Nat` can
  have a missing program value. A branch proving `True` stays private.
- Follow a proof through a saved function without dropping a separate
  amount used in an expression. Use the return type of a completed
  call to select a method on a pair. Limit a branch's proof name to
  that branch so a later use still points to the original definition.
- Distinguish [a split bill from its first part](docs/record-inputs.md#which-charge-is-missing-from-a-split-bill).
  Resolve methods on products, sums and selected fields. Follow local
  amounts through saved getters and delayed calculations. Keep proof
  helpers out of exports, program links and security scores.
- Follow [the selected billing method](docs/guide.md#which-method-prices-the-trip)
  even after the program saves a function under another name. Use
  written type arguments and respect local names that shadow parameters.
  Keep amounts visible inside callbacks and simple tactic wrappers.
- Follow a method through a typed map, an anonymous callback or a
  saved fallback. See [why two missing distances appear in different
  columns](docs/guide.md#why-do-the-two-missing-distances-appear-in-different-columns).
  Keep a record's program fields visible inside a list, option or index.
- Distinguish a type check on a known value from a declaration that
  gives a new name its own type. Trace an amount through a saved
  lookup even when the index and fallback arrive separately.
  [Compare the prices of loose pieces and boxes](docs/guide.md#why-do-three-loose-pieces-and-three-boxes-cost-different-amounts).
- Follow a price through optional indexing, nested collections and a
  converter saved inside a callback. Compare [two ways of reading a
  quantity](docs/function-inputs.md#why-can-the-same-lookup-produce-a-different-bill)
  that select different methods. Check which amount is missing even
  when the proof and the price change places.
- Find missing values in collection fallbacks and anonymous records
  without a written result type. Preserve field order inside pairs
  and multi-input callbacks. Check an index supplied to `List.get`
  while excluding its bounds proof.
- Resolve the field order of a local record when a later use supplies
  its type. Follow calls through explicit bounds proofs, tuple projections
  and saved lookups. [Find the missing charge](docs/record-inputs.md#where-does-a-saved-lookup-get-its-amount)
  among three identical blanks. Track a local number or proof through
  a second name. Keep numeric and Boolean literals masked
  in excerpts when they touch a symbol.
- Trace missing numbers through conditions, folds, lookups and recursion
  inside types. Recognize data goals recorded by Lean even if the same
  function already has an error in its body. Keep named input labels
  out of the dependency graph. Respect local bracket syntax when tracing
  methods on list and array literals.
- Follow function arguments after a lookup or recursor. Keep the
  amount visible when an adjacent calculation uses a proof. Trace
  methods used in a type and distinguish tactics from real program
  names inside nested tactic sequences.
- Distinguish local binders, method calls, name literals and checked names.
  In trusted mode, match Lean's same-file constants to surviving program
  tokens. Keep explicitly shown evidence and local proof edits out of the
  advice, including whitespace checks. Follow local type aliases across
  `show` and ascribed operands. Recognize scoped nonnegative scalar types.
- Distinguish names such as `trivial` bound to numbers from proofs returned
  through short functions, local bindings and branches. Respect the scope
  of parameter defaults and trailing helpers when tracing a call. Read
  each helper's own parameter types before checking its result and uses.
  Trace completed positional calls and distinguish a function named `next`
  from a tactic with the same spelling. Keep a written local predicate
  and its proof arguments separate from executable type families. Show
  a warning when duplicate definitions leave no unique destination.
  Read the result of a typed branch, match, helper or lambda even when
  the type has quantified binders. Keep method links and Boolean advice
  stable when a local proof precedes a result.
- Track named, positional and default arguments through short local
  calls. Respect defaults when saving a function or method, including
  explicit `optParam` types. Preserve the inputs of an `@` application.
  End a type alias when its annotation ends. Report a newly
  missing value even if the same function already has a retained error.
  Exclude proof-only uses from cohesion thresholds.
- Trace named inputs through earlier arguments even when one type
  determines another. Keep constructor fields and pattern variables local.
  Follow simple methods and functions bound by a match, including when
  a previous arm contains a proof. Use the type of each argument in
  equations that match more than one value.
- Keep the original meaning of a default when a later input reuses its
  name. Follow inferred argument types through grouped expressions and
  project helpers. The [credit example](docs/programs.md#which-value-does-the-caller-still-owe)
  shows why only one of two unfinished terms needs a program value.
  Follow named values, nested conditions and local aliases in these
  calls. Exclude helpers used only to supply evidence in a signature
  when counting a program's dependencies.
- Locate missing program inputs inside comparisons, including grouped
  calls and [mixed pairs](docs/programs.md#which-field-of-a-pair-is-missing).
  Preserve the role of a proof passed through a typed helper. Account
  for numeric inference and named arguments supplied out of order when
  deciding which input of a saved function remains open.
- Keep names local when a pattern reuses a parameter. Track evidence
  through unpacked fields and recognize prices selected from a list,
  an array or a pair. [Compare the results with Lean](docs/sources.md#local-patterns-and-comparisons)
  on local functions and branches.
- Keep approval-only names out of comparisons that use local function
  aliases and anonymous fields. Locate missing charges inside tuples,
  lists, arrays and arithmetic. Follow grouped parameters and distinguish
  the base of a [power](docs/programs.md#which-part-of-a-power-determines-the-price)
  from its exponent when a price is inferred.
- Read both sides of arithmetic inside branches and bindings. Distinguish
  a proof passed through a pipeline from a missing input to the same
  calculation. Follow explicit parameters in record fields, section
  variables and short function types with local definitions.
- Track a calculation made by a method on a proof. Follow named fields
  in constructor patterns and values selected by a lookup. Locate missing
  values after nested assignments in defaults and in the sizes of finite
  types. Compare [the two roles of an input](docs/sources.md#values-and-proofs-in-arguments).
- Check defaults written with `optParam`, including inside a signature.
  Track a missing index separately from the proof that it is in range.
  Keep proof edits out of method links and exported reports. Recognize
  updated collections even when the element type is supplied by name.
- Read mixed `|>` and `<|` calls in Lean's argument order. Follow a
  saved function through a type annotation, a pair or a branch.
- Match Lean's identifier alphabet, preserve the spelling of superscript
  notation in reports and refresh the offline CSLib signatures.
- Keep a type alias local through later bindings and stop it at the next
  field. Count genuine outer uses for cohesion. Rebuild the bundled CSLib
  interface in CI and verify all 401 labelled files.
- Follow scoped notation across explicit imports. Keep visible program
  values when a field, alias or type family shares the spelling of a
  predicate. Read common CSLib interfaces offline, even when assessing an
  individual file. Selected modules take priority over the packaged index.
  See [how to repeat the example study](docs/sources.md#cslib-program-boundaries).
- Page through large scopes, missing files and added files. Jump
  directly to a result page by number. Print the current selection.
- Flag an inverted Boolean condition (`CON007`) or a repeated simple
  calculation (`CON008`). Review deeply indented bodies (`FMT006`) and
  long runs of blank lines between declarations (`FMT007`). Each rule
  can be disabled. Recheck baselines before comparing scores.
- Use Lean Assessment Tool in the CLI and reports. Keep `lean-assess`,
  the `lean-code-assesser` distribution, `lean-code-assesser/v1` schema
  identifier, SARIF driver name and partial fingerprint keys stable.

## 1.20.0 — 2026-12-24

- Keep Verso prose and printed code examples out of program assessments.
  Recognize terminal `#doc` bodies, bounded `#docs` commands and `verso`
  terms. Show their start lines under **Scope**.
- Preserve the surrounding Lean expression and resume assessment after
  the closing delimiter. Check document genres after local bindings.
  Avoid comparing omitted contents when reporting identical branches,
  duplicate bodies or possible moves.
- Keep an `open … in` or `set_option … in` expression with the definition
  or proof that requires it, even when it starts in the first column.
  Flag a missing value after the final `in`. Keep indented scopes
  introducing commands out of the previous declaration's line count.
  Recheck saved comparisons when these boundaries have changed.

## 1.19.0 — 2026-12-24

- Compare matching observations on named programs across files. A possible
  move keeps the finding new. Severity gates and scoring stay unchanged.
- Display active rule settings, exclusions and the gate criteria with the
  report. Carry the policy and gate in SARIF run properties.

## 1.18.1 — 2026-12-24

- The public Lean Assessment Tool repository and the Python wheel include
  the Apache-2.0 license and the attribution for the Lean indexes.
- The GitHub Actions job and merge gate use the repository's required
  `build` check. The gate follows the live default branch and checks
  individual commit comments alongside pull request conversations.
  Assessment rules and weights are unchanged.

## 1.18.0 — 2026-12-24

- Source review follows precedence and associativity in visible local
  judgments. It keeps program data that contains a proposition and
  excludes proofs about programs using other operators.
- Recognize simple predicate type aliases and direct notation with a
  fixed argument. Competing interpretations and unsupported forms
  can still require trusted Lean. Report fields and weights are unchanged.

## 1.17.0 — 2026-12-24

- [Review a project folder](docs/guide.md#review-a-project-folder) in a supported
  browser. The workbench keeps module paths through assessment, editing,
  comparison and ZIP export. Two modules can share the same final filename.
- Review which files will be assessed before submitting. Folder selection skips
  hidden entries, `node_modules`, `__pycache__` and files outside `.lean`.
  Empty Lean modules stay in the file list. Rejected selections keep prior edits.
- ZIP exports check each path for ambiguous or reserved names. Pasted code and
  individual file uploads remain available without directory selection.
  The scoring rules, CLI and saved-report format are unchanged.

## 1.16.0 — 2026-12-24

- Review [branch simplifications](docs/branches.md) at the opening
  `if`, including inside nested conditions. Changing this location
  alone retains the earlier finding in baseline comparisons.
- The scanner checks the identity of `id`, `true` and `false` and
  skips conditional rewrites with visible actions and dependencies.
  A nested `bif` has its own branch location and counts toward the
  decision limit. Explicitly qualified names are recognized.
- Both `↦` and `=>` introduce ordinary function bodies. This can
  correct which callback inputs are excluded and which program holes
  are scored. Refresh a baseline on the same code for comparisons
  involving these changes.
- Source review follows the declared types of returned functions
  and nested bounded pairs. Finishing a proof in one branch leaves
  any missing values in adjacent branches visible.
- An excluded proof argument still makes a function call. The scanner
  keeps those calls distinct from returning the function itself. It
  checks the scope of `ite` and `dite` before treating their inputs as
  branch results.

## 1.15.0 — 2026-12-24

- The source scanner follows recorded `Std` imports, including narrower
  map and set modules. It separates membership and bounds proofs from
  ordinary values, including calls on explicitly typed declarations.
- Findings follow [operation names](docs/references.md) through namespaces,
  opens, renamings and exports. An expression can open a namespace
  locally. Parameter defaults and typed fields keep their own bindings.
  Trusted assessments label confirmed references with compiler evidence.
- Binders in a result type keep their own scope. A recognized
  `Decidable p` constraint can identify an inferred proposition.
  Regenerate comparison baselines on the same source revision to account
  for the changes in proof exclusions and operation findings.

## 1.14.0 — 2026-12-24

- Source review distinguishes explicit proof inputs of known functions
  from program arguments, including supported standard library methods.
  It also tracks supported section variables, `@` applications, bit
  vector widths and bounds proofs. See the [examples and limits](docs/function-inputs.md).
- Mixed delayed goals keep missing values at the point where they are
  supplied. Proof steps and executable cleanup actions have separate scope.
- Exact deductions follow the published tie rule, including at gate
  thresholds. Earlier saved reports retain their original results. Create
  a fresh baseline when comparing projects affected by these changes.

## 1.13.0 — 2026-12-24

- Trusted assessments report failed `#guard` checks at the assertion
  with **COR011**. Each failure counts once. Reports omit the expression
  printed by Lean. Proof-only diagnostics stay outside scoring.
- Source and trusted reports show the number of recognized checks
  separately from the program size. A check-only file keeps an
  unavailable score, and a failed check can still stop the error gate.
- With compiler evidence of unresolved local recursion, a scope notice
  identifies affected checks and suggests a repair. It leaves grades
  and gates unchanged.
- Source review uses explicit callback types to separate proof and
  program arguments, including in local functions and piped calls.
  A proof at the start of a computation no longer hides later program
  errors. Unreachable actions keep the compiler warning. The scanner
  uses the written callback types where Lean skipped those actions.
- Bitwise `|||` and `&&&` no longer count as Boolean branches. Recreate
  baselines if these operators or changed proof exclusions affect your
  project.
- Finding rows keep line and column numbers visible on small screens.

## 1.12.0 — 2026-12-23

- In trusted reviews, track which program inputs Lean actually uses. This
  recognizes implicit tactic choices and distinguishes shadowed names,
  named arguments and field labels. Unfinished and rejected programs
  keep their errors without introducing unused-parameter advice.
- Separate declaration-wide lint messages from program errors, including
  when Lean promotes warnings to errors. Report a generated program
  placeholder at its declaration if it has no more precise location.
  This includes data supplied by a default tactic at the call site.

## 1.11.0 — 2026-12-23

- Printed reviews identify the selected range, applied filters, report
  totals and version. Long paths wrap and the current detail follows the
  rows. Search text, dialogs and navigation controls stay off the page.

## 1.10.0 — 2026-12-23

- Reopen saved JSON assessments and comparisons in the local workbench.
  Inspect scores, locations and exclusions without the original project.
  The viewer keeps the selected report in the browser and marks it read-only.

## 1.9.0 — 2026-12-23

- Recognize the module header before scanning declarations. Preserve
  modifiers, quoted and Unicode names, several imports on a line and
  the first definition immediately following a quoted module name.
- Keep later commands out of the dependency graph and proof lookup.
  A file named `since.lean` can no longer supply a type solely because
  the module states a deprecation date.
- Follow visible re-exports within the selected source files, including
  modules that only forward imports. Distinguish a public signature from
  an implementation that has access to private names via `import all`.
- Resolve chained exports, relative opens and qualified definitions in
  their declaration scope. Keep the surrounding namespace for `_root_`
  declarations. Check instance fields before the new instance name can
  hide its class.
- Verify spelling and source positions against Lean's full header
  parser. Report disagreement with its fast import scanner separately.
  Cross-check program and proof positions against compiled library records.

## 1.8.0 — 2026-12-23

- Keep proof exercises out of programming grades when their types use
  Boolean tests, explicit type arguments or local bindings. Preserve
  data-producing examples with the same names and shapes.
- Distinguish simple predicate notation from equations and data notation,
  including a local redefinition of equality. Recognize standard Lean
  specifications written as Hoare triples.
- Recognize records of proofs, simple calls on typed parameters and
  instances of `Trans` with a known target relation. Keep mixed records
  and data-bearing instances in scope. Exclude the rest of a nested
  tactic after a semicolon from excerpts and comparisons.
- Use the compiler's result sort for local type declarations in trusted
  review. In source mode, track earlier fields, visible parent types,
  projections and explicit constructor names.
- Exercise proof rewrites and adjacent code repairs in the browser, the
  source scanner and the optional Lean compiler path.

## 1.7.0 — 2026-12-23

- Map imports in multi-library projects with repeatable `--source-root`
  or a `source_roots` policy. Use those paths for direct predicate
  recognition and local dependency analysis.
- Explain possible source directories, ambiguous imports and roots with no
  selected files in all report formats. Review paths by keyboard in HTML.
- Preserve anchored file names, refuse mismatched layout baselines and
  leave project scripts untouched during source review.
- Keep nearer imported data types visible when an outer predicate shares
  a name. Respect selective, renamed and quoted predicates in source review.
- Apply the per-file finding limit after cycle detection too. Include
  import-only files in path advice without assigning them a program score.

## 1.6.0 — 2026-12-23

- Keep built-in HTML prose, comments and literal attributes out of program
  checks and excerpts. Retain Lean expressions in content and attributes.
- Cover `#html` execution and data-producing tactics in content and
  attributes. Distinguish common uses of a local `html` parameter with
  the modulo operator from the markup notation.
- Treat ProofWidgets `jsx%` markup as data while retaining Lean terms.
  Recognize simple local `syntax` declarations when checking delimiters.
- End multiline declaration ranges on the last line of the final retained
  token. Verify Unicode edit selection inside a markup interpolation.
- Preserve subsequent definitions after quotations with custom braced
  punctuation. Defer inferred delimiter errors to successful elaboration of
  the affected declaration, independently of failures inside excluded proofs.

## 1.5.0 — 2026-12-23

- Show a failed gate beside the overall score. In other assessments show
  the most severe finding count, no findings or no program code.
- Highlight new findings even when rounding leaves the score unchanged.
  Keep the New badge visible on narrow displays. Scoring and exit rules
  are unchanged.
- Align visible and accessible dimension labels. Exercise keyboard filters
  and both the failed-gate and advisory cases at a rounded 100.
- Keep the file, search, severity and comparison filters when selecting a
  dimension. Clearing a single file restriction retains other filters.

## 1.4.0 — 2026-12-23

- Anchor selected files to an explicit project directory with `--project-root`.
  Keep paths and identities consistent in whole-project and targeted scans.
  The default stays relative to the common input directory.
- Reject outside inputs, symlink anchors and ambiguous use with stdin. Apply
  exclusion patterns to root-relative paths and keep SARIF locations portable.
- Check inputs before reducing parent segments. Preserve literal paths in
  rendered Markdown, including filenames with ampersands and punctuation.
- Match quoted module components for direct predicate imports, duplicate
  imports and the local dependency graph. Keep literal dots distinct from
  directory separators.

## 1.3.0 — 2026-12-23

- Warn about likely mismatches between direct values and 19 explicitly
  annotated primitive types. Provide a type-specific example and preserve
  compiler authority in trusted mode.
- Select a complete negative numeral or unit value when repairing it in the
  browser. Keep the new-assessment button readable as its role changes.
- Mask numeric and Boolean tokens in program excerpts. Recognize scientific
  and octal syntax. Retain grouped tactic values in default arguments,
  explicitly typed expressions, pairs and local bindings.
- Add an independent comparison with Lean across 209 annotated programs.

## 1.2.0 — 2026-12-23

- Reveal the selected source horizontally and vertically, including on small
  screens with non-ASCII text and tab stops.
- Save assessed Lean text separately from the report. Download one working
  file or an in-memory ZIP with portable filenames. Originals stay unchanged.
- Retain program instances that accept predicate functions. Classify conditional
  and match result branches separately. Preserve data and proof positions when
  branches have a common constructor.
- Extend the Lean comparison to 17 library modules with 1,406 typed positions.

## 1.1.0 — 2026-12-23

- Revise a finding in the browser, edit across files and compare with the
  previous submission. Download the same comparison as offline HTML or JSON.
- Separate missing files from resolutions. Suppress score changes across
  different file sets. Preserve v1.0 baselines and record earlier locations.
- Recognize predicate parameters, local structure defaults and proof fields,
  checked getters, optional indices and explicit or named constructor arguments.
  Keep unfinished data and redundant branches visible.
- Recognize help queries containing declaration keywords and give concrete
  alternatives for partial access to a list head.

## 1.0.0 — 2026-12-23

- Assess six dimensions of Lean 4 program quality with 39 documented rules.
- Inspect excluded proofs and compare repeated assessments with stable fingerprints.
- Review source offline or opt into Lean 4.38.0-rc2 metadata for trusted programs.
- Use the local browser workbench, installable CLI and five report formats.
- Validate the JSON contract, SARIF output, policy gates and review requirements.

This is a local release. No external package registry or hosted service is required.

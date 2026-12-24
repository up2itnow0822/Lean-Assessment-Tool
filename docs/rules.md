# Rule reference

Use `lean-assess rules ID` to inspect one rule and `lean-assess rules --json`
to export the catalog. Confidence concerns the observation. Even an accurately
identified operation can be appropriate. Review the context before changing code.
The [guide](guide.md) explains the thresholds and score calculation.

## Correctness

### COR001 · Unfinished program

Error · high confidence

A program value or default argument contains sorry, admit or sorryAx. Trusted mode can also detect generated placeholders.

Replace the placeholder with a value of the declared type. Exercise the affected branch.

### COR002 · Panic or unreachable path

Warning · high confidence

The implementation mentions panic, panic!, unreachable! or IO.Process.exit.

Handle the unexpected case explicitly. Return Option or Except when failure is expected.

### COR003 · Partial data access

Warning · medium confidence

An unchecked access appears, including xs[i]!, head!, get!, min! or find!.

Use xs.head? or xs.headD fallback for a list head. For indexing, use xs[i]? or a bound witness. Handle missing values explicitly.

### COR004 · Termination left unchecked

Warning · high confidence

A partial declaration opts out of the usual termination check.

Document the stopping condition. Use structural recursion or an explicit decreasing measure.

### COR005 · Incomplete syntax

Error · high confidence

A literal, comment or delimiter is incomplete, or a recognized declaration lacks a value.

Close the indicated construct and supply a complete value. Recheck with the Lean compiler.

### COR006 · Lean rejected program code

Error · high confidence

Lean reported an error at a retained program location in trusted mode.

Use the compiler diagnostic to repair the indicated program, then rerun trusted assessment.

### COR007 · Lean diagnostic

Warning · high confidence

Lean reported a program warning in trusted mode, outside the dedicated linter rules.

Read the compiler message and resolve the warning at its origin.

### COR008 · Repeated declaration name

Warning · medium confidence

Two named program declarations in one file have the same qualified name.

Verify the namespace and rename or combine the declarations if they denote the same object.

### COR009 · Value supplied by an axiom

Warning · medium confidence

An axiom or constant supplies data without executable code.

Implement the value or replace the assumption with an explicit parameter.

### COR010 · Likely literal type mismatch

Warning · medium confidence

A direct value conflicts with an explicit primitive result type under standard Lean instances in source mode.

Check the annotation and the intended value. A project-specific conversion or instance can make this valid. Confirm with Lean on trusted code.

### COR011 · Lean assertion failed

Error · high confidence

In trusted mode, Lean reported a false #guard or a program error in the check.

Compare the expected result with the implementation. Check the input and result types, then rerun Lean on the trusted file.

## Conciseness

### CON001 · Redundant Boolean branch

Info · high confidence

The branches of an ordinary conditional return the Boolean constructors true and false, in that order.

Return the Boolean condition directly. For a proposition, use decide when appropriate. Check the result type in Lean.

### CON002 · Immediate let return

Info · medium confidence

A simple let binds a value and immediately returns its name.

Return the expression directly if the name adds no explanatory value.

### CON003 · Repeated implementation

Warning · medium confidence

Two def or abbrev bodies in one file have identical projected token sequences at or above duplicate_tokens.

Extract the shared expression or call a common definition. Keep distinct semantics explicit.

### CON004 · Repeated import

Info · high confidence

Two imports have the same module and modifiers in a file with program units.

Keep one equivalent import. Preserve distinctions between public, meta and import all.

### CON005 · Identical branches

Info · medium confidence

Both arms of an ordinary conditional contain the same atomic expression.

Check for a missed case. Keep the test if it controls evaluation or has effects. Otherwise return the shared value and check for unused parameters.

### CON006 · Redundant identity application

Info · medium confidence

The complete body applies Lean’s identity function to one identifier, number or literal.

Return the argument directly unless id guides type inference or documents a deliberate conversion.

### CON007 · Inverted Boolean branch

Info · medium confidence

The branches of an ordinary conditional return the Boolean constructors false and true, in that order.

Negate the test. For a Boolean b, try !b. For a decidable proposition p, try !(decide p). Check both outcomes and preserve any effects.

### CON008 · Repeated branch calculation

Info · medium confidence

An ordinary conditional repeats the same simple arithmetic operation and operands in both arms.

Check for a missing case first. If the calculation really is shared and the test is safe to omit, return it once. Check both outcomes in Lean.

## Formatting

### FMT001 · Trailing whitespace

Info · high confidence

A retained token is followed only by whitespace before the line ends.

Remove spaces or tabs at the end of this program line.

### FMT002 · Tab in Lean whitespace

Warning · high confidence

Whitespace separating program tokens or preceding the first token contains a tab.

Use spaces outside strings and comments. Preserve the intended block indentation.

### FMT003 · Long program line

Info · high confidence

The last visible program token ends beyond line_length. Lines crossing proof fragments are exempt.

Break the expression at an argument or operator and indent the continuation.

### FMT004 · Tight operator spacing

Info · high confidence

An annotation or assignment touches an adjacent token in program syntax.

Separate the annotation or assignment operator from adjacent terms with spaces.

### FMT005 · Missing space after separator

Info · high confidence

A comma or semicolon is immediately followed by a nonclosing token.

Insert one space after this comma or semicolon when another term follows.

### FMT006 · Deeply indented result

Info · medium confidence

A single-line def or abbrev body starts at least eight spaces in on the line after an unindented declaration header.

Align the result with nearby declarations. Lean's standard library uses two spaces for a body. Check that the change preserves the parse.

### FMT007 · Long gap between definitions

Info · medium confidence

At least four blank lines separate adjacent unindented def or abbrev declarations, with no intervening comment or command.

Use a shorter gap if these definitions belong together. If they begin distinct sections, consider explaining the new section in a comment.

## Security

### SEC001 · Unsafe declaration

Warning · high confidence

The unsafe modifier marks a trust boundary.

Minimize the unsafe region and document the representation and lifetime invariants.

### SEC002 · Unchecked representation or IO escape

Warning · high confidence

An operation such as unsafeCast, unsafeIO, unsafeBaseIO or unsafeEIO escapes a checked interface.

Prefer typed conversion or an explicit IO return type. Audit all callers of the unsafe operation.

### SEC003 · External implementation boundary

Warning · high confidence

An extern, implemented_by or export attribute crosses an implementation boundary.

Verify the native ABI, data ownership and linkage. Document how the replacement agrees with Lean.

### SEC004 · Process execution boundary

Warning · high confidence

A recognized IO.Process entry point can start or replace a process.

Use a fixed executable and argument array. Validate untrusted arguments and limit child privileges.

### SEC005 · Code can run during elaboration

Warning · high confidence

A recognized initialization, evaluation or metaprogramming command can execute outside ordinary calls.

Keep builds reproducible. Isolate effects in a runtime entry point or a separately trusted tool.

### SEC006 · Bidirectional text control

Warning · high confidence

A Unicode bidirectional control occurs on a program line outside excluded ranges.

Remove directional overrides or express intentional control characters as visible escapes.

### SEC007 · File removal boundary

Warning · high confidence

The implementation names an IO.FS file or directory removal operation.

Constrain paths to an authorized directory and prefer recoverable operations.

### SEC008 · Dynamic code loading

Warning · high confidence

The implementation names a recognized plugin or dynamic library loader.

Restrict the origin of native extensions and verify their identity before loading.

## Clarity

### CLR001 · Public API lacks documentation

Info · high confidence

A named public declaration lacks a documentation comment or inherit_doc marker. Examples and instances are exempt.

Add a /-- ... -/ comment describing behavior, input assumptions and failure cases.

### CLR002 · Inferred public result

Info · high confidence

A public def or abbrev leaves its result type to inference.

Consider writing an explicit result type to make the public contract easier to inspect.

### CLR003 · Many control-flow decisions

Warning · medium confidence

The count of control-flow tokens and alternatives exceeds decisions.

Name the major cases and extract independent decisions into helpers.

### CLR004 · Long declaration

Info · high confidence

The count of distinct retained program lines exceeds declaration_lines.

Split separate stages into named helpers while keeping their types and invariants visible.

### CLR005 · Large parameter list

Info · medium confidence

Explicit names in parenthesized parameter groups exceed parameters.

Group related arguments in a structure or give intermediates a domain-specific name.

### CLR006 · Unused program variable

Info · high confidence

An explicit data parameter has no use in the elaborated program after proof exclusion or in the rest of its signature.

Check the API and any proof dependencies before removing the parameter. Prefix an intentionally unused name with _.

### CLR007 · Debug trace in a program

Info · high confidence

The implementation contains a debugging trace operation.

Remove temporary tracing or use a deliberately configured logging facility.

## Cohesion

### COH001 · Local module import cycle

Warning · high confidence

A cycle connects matched local imports between modules that contain programs.

Extract shared interfaces into a lower-level module so the dependency arrows are acyclic.

### COH002 · Disconnected groups of definitions

Info · low confidence

At least three groups of named definitions are disconnected, none spans half the file, and the file meets cohesion_minimum.

Review whether separate groups belong in separate modules. Shared domain types may justify keeping them together.

### COH003 · Wide local dependency surface

Info · medium confidence

A declaration explicitly references more local definitions than dependencies allows.

Group related operations behind a small interface and keep coordination code thin.

### COH004 · Large public surface

Info · medium confidence

The count of named public program declarations exceeds public_limit.

Keep implementation helpers private or move a coherent subset into a focused namespace.

# Lean Assessment Tool specification

## User-visible requirements

- REQ-001 When a file, directory or UTF-8 stdin is supplied, the CLI shall produce deterministic programming-only results with six dimension scores, weights and locations.
- REQ-002 When input contains proof declarations, embedded proofs or proof-only files, assessment shall exclude recognized proofs before all scoring and report exclusions. Empty scope shall have null scores.
- REQ-003 When the user explicitly requests trusted Lean, the tool shall use compiler diagnostics and proof metadata, keep data definitions with tactic bodies, and surface unavailable compiler evidence.
- REQ-004 When a reviewer opens a finding, the report shall give a stable rule, severity, dimension, location, supporting observation, confidence and repair guidance.
- REQ-005 When requested, the CLI shall produce portable text, JSON, SARIF, Markdown and interactive offline HTML. Each format shall derive from the same assessment.
- REQ-006 When given a previous JSON assessment, the CLI shall classify new, retained and resolved findings without letting line shifts alone create regressions.
- REQ-007 When a policy gate fails, the CLI shall return 1. Invalid input or unavailable required tools shall return 2. An ordinary successful review shall return 0.
- REQ-008 When input is untrusted, default analysis shall avoid executing source, loading project plugins, following symlinks or interpreting source as active report markup.
- REQ-009 When a programmer uses the local browser app, the app shall accept pasted and uploaded programs, show filterable diagnostics, and export results without an external service.
- REQ-010 When installed into a clean environment, the command shall provide help, rule documentation and a doctor check without a Lean dependency for source review.
- REQ-011 When files import local modules or definitions share references, the tool shall derive cohesion observations from program relationships while leaving proof-only units out of score denominators.
- REQ-012 When a proposed merge is evaluated, the project policy shall require all checks green, all comments resolved and a matching reviewed head.
- REQ-013 When the active assessment was submitted locally, a programmer shall be able to revise any file, jump to a finding and compare a new assessment against the previous submission without losing unchanged files or storing code persistently.
- REQ-014 When baseline file sets change, the tool shall distinguish out-of-scope findings from resolutions, withhold the score delta and identify added and missing files.
- REQ-015 When recognizable typed constructors, predicate arguments and checked lookups mix data with proof obligations, the tool shall suppress the proof positions and retain errors in data positions.
- REQ-016 When an edit target is beyond the visible source field, the workbench shall reveal the target horizontally and vertically and select the right Unicode text.
- REQ-017 When explicitly requested, the workbench shall download a separate copy of the last submitted Lean files, preserving their contents and keeping full source out of assessment exports and storage.
- REQ-018 When a program type includes a function-valued predicate argument or a data-valued conditional, the source engine shall retain its implementation and its program findings.
- REQ-019 When a direct literal conflicts with a supported explicit primitive result type in source review, the tool shall identify the literal and likely type conflict, avoid known local overrides and defer to the compiler in trusted review.
- REQ-020 When the caller specifies an explicit project root, all input paths shall be checked against that directory and all labels, exclusion patterns, fingerprints and SARIF URIs shall use stable root-relative paths. The option shall not expand the input set.
- REQ-021 When rendering HTML or the local workbench, the score panel shall show an unmet gate in preference to a rating or finding count. Otherwise it shall show the most severe finding count or an explicit empty state. A comparison shall call attention to new findings even with no score change.
- REQ-022 When navigating dimension filters, each button shall expose its visible label and score in order to assistive technology. Keyboard activation shall toggle that filter and preserve focus. The toggle shall retain the other active finding filters.
- REQ-023 When the input uses built-in HTML literals, ProofWidgets `jsx%` or `#html`, the tool shall recognize evaluation, treat the markup as data, inspect interpolated program expressions including data-producing tactics, exclude recognized proofs and retain source coordinates. A missing outer closure or excessive interpolation depth shall be visible to the caller.
- REQ-024 When a syntax quotation contains custom punctuation inside a braced production, the tool shall preserve subsequent declarations. Source review shall recognize complete uses of simple local `name%` syntax with literal punctuation and atomic arguments without disabling other rules. A successful trusted declaration shall take precedence over inferred delimiter errors, independently of diagnostics inside proofs.
- REQ-025 When explicit source directories are supplied by command line or policy, use the same unique, exact module mapping for direct imports and source-mode recognition of imported public predicates. Resolve nearer data types before outer predicates. Recognize selective opens and optional name quoting. Preserve file selection, anchored paths, Unicode locations and quoted module segments. Reject baselines from a different layout.
- REQ-026 For unresolved imports, show potential directories when a multi-part path has one suffix match. Show unmatched explicit directories and count ambiguous names. Suggestions shall never resolve an import or change a score. All five report formats shall carry this information. Offline HTML shall support keyboard review of long directory lists.
- REQ-027 When a type contains a simple local binding, a visible Boolean test or a direct type specialization, the assessment shall distinguish evidence of that test from ordinary program data. Proof edits shall preserve all scores, identities and gates. An adjacent data hole shall remain actionable in both modes.
- REQ-028 When visible local notation expands directly to a recognized predicate, exclude declarations proving the judgment. Preserve patterns in equations, data of the same shape in a separate section, and overloads whose sort is unknown. Recognize standard assertion pairs around a program in a Hoare triple.

- REQ-029 When reading a Lean module, the tool shall use its explicit import declarations for module links, duplicate checks and proof classification. Preserve one identifier per import, modifiers, order and location, including adjacent imports on one line. Ignore words from subsequent commands and attributes.

- REQ-030 When selected modules re-export a predicate or a data type, use only the declarations visible through their imports. Reflect public signatures and private implementation scopes, ordinary and all imports, and legacy modules. Keep dependency counts direct and terminate on cycles.

- REQ-031 When a reviewer chooses a supported assessment JSON file in the local app, display its results and comparison as saved read-only data. Preserve the original JSON values on export. Make no requests to read the report and offer no source actions for it. Verify with CLI and browser reports, trusted mode, proof-only results, keyboard navigation and narrow layouts.
- REQ-032 When a chosen report is invalid, unsupported or beyond the documented limits, report the error without disturbing the current assessment or working copy. Treat strings as plain text, discard cancelled reads and never run code from a report. Test malformed inputs, late completion, large files and closed dialogs.

- REQ-033 When printing the current browser review, identify the section and the range of rows shown, the number matching, the report total and any active filters. Show file selections, scope limits and the selected detail. Keep report-wide scores, gate reasons, excluded proof counts and the assessment version distinct from the selection.
- REQ-034 When printing from the workbench, a saved assessment or standalone HTML, hide controls, search inputs and dialogs. Describe an active search without adding the query to the printout. Preserve long paths, visible declaration summaries and expanded scope evidence. Printing shall leave the review, exports and submitted sources unchanged and require no network.

- REQ-035 In trusted mode, a program parameter used by an elaborated data expression shall not be marked unused, including implicit selection in tactic code. Shadowing with the same spelling shall not hide the absence of a reference. Report the original parameter location. Verify against executable examples, binding identity and intentionally unused parameters.
- REQ-036 Unfinished or rejected program bodies shall not cause removal advice for their parameters. Proof terms, including admitted proofs, shall not supply or erase evidence of program use. Retain program errors and observations for complete neighboring declarations. Keep source mode free of compiler calls.
- REQ-037 When trusted Lean reports a failed `#guard` or a program error that prevents its evaluation, the assessment shall identify the check, count one correctness error and apply comparison and gate policy. It shall exclude proof diagnostics, avoid echoing expression values and respect consumed messages.
- REQ-038 Where `#guard` appears, the CLI, saved reports and browser shall distinguish the count of checks from program size and label the evidence mode. Source review shall run nothing and make no assertion outcome claims. Checks shall not dilute program scores.
- REQ-039 When trusted Lean leaves an unresolved value in a local recursive expression in a recognized program check, the assessment shall identify the check and explain how to test the helper separately. The notice shall not score the check, duplicate an error or describe hidden proof content.
- REQ-040 For direct calls to parameters with ordinary explicit arrows and recognized data and proof domains, the assessment shall report missing program values at their argument positions and exclude proof arguments. Verify against Lean, including proof renames, shadowed names, tactic alternatives, nested statements and a callback passed to another function. Check the selected method after a collection lookup, including a fallback that determines which inputs are proofs.

- REQ-041 For a direct call with an unambiguous supported source signature, use the written parameter types to distinguish explicit proof inputs from values. Preserve this distinction through selected imports, named arguments, grouping, pipes and shadowing.
- REQ-042 When a supported standard function is called with a known receiver or its qualified name, apply the same proof boundary in both forms. Keep neighbouring value arguments visible and check the result against Lean.
- REQ-043 When a known constructor leaves data and proof goals for `where finally` or `by refine`, report missing data at its supplying expression. Keep proof steps out of the grade in named and bullet cases. Use actual goal types in trusted scans.
- REQ-044 An executable `try … finally` cleanup shall retain program diagnostics independently of delayed proof clauses in the same declaration. Verify with distinct data and proof changes.
- REQ-045 When calculating score deductions and weighted totals, round the exact quantities to the nearest integer with ties to even. Apply the same rule to saved-report verification for the new version. Earlier valid v1 reports shall open with their recorded scores and gates.

- REQ-046 When a recognized imported library operation has explicit proof parameters, exclude those arguments from assessment in qualified, opened and supported method forms. Preserve data coordinates, scores and comparisons across proof edits. Check narrow imports, module scope and local declarations with the same spelling.
- REQ-047 When an identifier is visibly bound to a local value or nearer project declaration, a matching library spelling alone shall not trigger an operation finding. Keep ordinary placeholder syntax and genuine references in nearby scopes visible.
- REQ-048 When a supported operation is referenced through a namespace, an open, a renaming or an export, locate the finding at the reference. Check compiler identities in trusted mode and report neither proof references nor duplicate occurrences. Verify the positions in offline reports and SARIF.

- REQ-049 When an ordinary conditional has redundant Boolean arms or identical atomic arms, identify the matching `if` in reports and the editor, including nested cases. Preserve earlier finding identities across a location-only change and test with proof edits.
- REQ-050 When giving simplification advice, distinguish the identity function and Boolean constructors from names bound to other values. Skip conditional rewrites that would discard a visible nested action or a dependency on a branch binder. Check actual Lean results before and after representative edits.
- REQ-051 When a programmer uses either accepted lambda arrow, the same values and proof arguments shall be in scope. Test ordinary and typed lambdas and preserve the original spelling and source offsets.
- REQ-052 When a function returns another function or a pair of bounded values, the scanner shall retain unfinished calculations and exclude identifiable proof arguments and their deferred steps. Test adjacent conditional and equation branches, independent tactic goals and calls with different input and result types. Compare both modes before and after proof edits and repairs.
- REQ-053 When a supported browser selects a folder, associate each eligible Lean file with its relative path inside that folder before reviewing it. Preserve distinct paths with equal final names. Keep the root name private. Check that imports, findings, proof exclusions and scores agree with reviewing the same files at the CLI.
- REQ-054 When the reviewer selects a folder, skip hidden, generated and unrelated entries before reading source text. Show the selected scope before submission. Keep the previous editor contents after cancellation or a rejected selection. Preserve paste and individual file review when directory selection is unavailable.
- REQ-055 When the reviewer edits and compares folder sources, track changes by relative path. On a working-copy request preserve the assessed labels and text in a ZIP even for a single nested file. Reject nonportable paths and collisions. Keep source text separate from assessment exports.

- REQ-056 When a visible judgment includes other operators, the scanner shall use the applicable local declarations, operand precedence and token boundaries to determine the outer result. Test proof edits, data with relation-valued inputs, operators with shared prefixes and indistinguishable overloads.
- REQ-057 When a notation directly applies a known predicate using a fixed argument, or uses a predicate inferred through an earlier simple type alias, exclude its proofs. Preserve data with similar notation, local shadowing and unfinished implementations. Verify with Lean and previously labelled course files.

- REQ-058 When comparing across paths, the assessor shall hint at a possible move only for a unique remaining pair with matching rule, evidence, named projected declaration and local observation. Ignore recognized proof edits. Withhold the hint on ambiguous copies, changed program tokens and older reports without this evidence.
- REQ-059 When reporting a possible move, show the earlier and current locations and keep the original state, score, gate, scope and SARIF fingerprint. Reject malformed keys and inconsistent saved links. Treat a move as uncertain, including in the multi-file editor.
- REQ-060 When the user reads the assessment, surface the active rule settings, path exclusions, ignored rules, scoring weights, source directories and gate conditions. Preserve safe text in offline, print and machine formats. Explain both passing and failing comparisons.

- REQ-061 When a supported Verso document is present, the assessor shall report the start in scope, exclude illustrative text from program and proof analysis and preserve the surrounding program, including code that follows a bounded document.
- REQ-062 When a document marker is quoted, incomplete or uses an unsupported fence, assessment shall retain the rest of the file. Exercise ordinary Lean, paired document edits, compiler and browser review without loading project extensions in source mode.

- REQ-063 When reviewing program units, the user shall be able to search all declarations by file or name and inspect visibility, documentation, decisions and direct same-file relationships. Repeated names shall never select an arbitrary definition.
- REQ-064 When following a program reference, show the relevant target or referencing declaration and allow return. Offer source navigation only for live inputs. Preserve saved JSON, keyboard access, narrow layouts and a meaningful printed selection.
- REQ-065 When a file list exceeds the first page in scope or a comparison, every path shall remain reachable. Preserve missing versus added labels, earlier locations, unresolved checks, comparison outcomes and score rules.
- REQ-066 When ordinary branches return false then true or repeat a simple arithmetic expression, suggest a review at the conditional. Respect shadowing, nested branches, longer expressions, binding differences, omitted content and visible effects.
- REQ-067 When simple declaration layout has extreme initial indentation or a long gap, identify the relevant program line. Keep ordinary indentation, comments and proof whitespace out of the new advice. Allow the policy to ignore either convention.
- REQ-068 When a user follows the programming review guide, the examples shall distinguish a wrong output detected by a trusted check from a style preference or a contextual disclosure decision. Retain the installed command, schema and existing machine identifiers under the project name.

## Architecture and acceptance

Parse first, project to program regions, apply declaration and graph rules, aggregate once
and render multiple views. A trusted Lean 4.38 bridge supplies semantic spans and messages.
The local app calls the same static engine. Reports declare the schema and engine used.
Minor versions preserve v1 report fields. Incompatible changes require a new schema and
migration instructions. Roll back by installing a retained wheel in a separate environment.
No database or online service is required. See SECURITY.md for boundaries and abuse cases.

Test with paired programs, real Lean, the unbuilt source corpus, generated machine reports,
local browser sessions and clean-room installations. Record verification in GOAL.md.

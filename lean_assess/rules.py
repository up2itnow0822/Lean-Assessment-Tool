"""Versioned diagnostic catalog shared by the CLI, UI and SARIF driver."""

from dataclasses import asdict, dataclass

DIMENSIONS = ("correctness", "conciseness", "formatting", "security", "clarity", "cohesion")
PREFIXES: dict[str, str] = dict(
    zip(("COR", "CON", "FMT", "SEC", "CLR", "COH"), DIMENSIONS, strict=True)
)
SEVERITIES = ("error", "warning", "info")


@dataclass(frozen=True)
class Rule:
    id: str
    severity: str
    title: str
    trigger: str
    advice: str
    confidence: str = "high"

    @property
    def dimension(self) -> str:
        return PREFIXES[self.id[:3]]

    def describe(self) -> dict:
        return {**asdict(self), "dimension": self.dimension}


CATALOG = (
    Rule(
        "COR001",
        "error",
        "Unfinished program",
        "A program value or default argument contains sorry, admit or sorryAx. Trusted mode can also detect generated placeholders.",
        "Replace the placeholder with a value of the declared type. Exercise the affected branch.",
    ),
    Rule(
        "COR002",
        "warning",
        "Panic or unreachable path",
        "The implementation mentions panic, panic!, unreachable! or IO.Process.exit.",
        "Handle the unexpected case explicitly. Return Option or Except when failure is expected.",
    ),
    Rule(
        "COR003",
        "warning",
        "Partial data access",
        "An unchecked access appears, including xs[i]!, head!, get!, min! or find!.",
        "Use xs.head? or xs.headD fallback for a list head. For indexing, use xs[i]? or a bound witness. Handle missing values explicitly.",
        "medium",
    ),
    Rule(
        "COR004",
        "warning",
        "Termination left unchecked",
        "A partial declaration opts out of the usual termination check.",
        "Document the stopping condition. Use structural recursion or an explicit decreasing measure.",
    ),
    Rule(
        "COR005",
        "error",
        "Incomplete syntax",
        "A literal, comment or delimiter is incomplete, or a recognized declaration lacks a value.",
        "Close the indicated construct and supply a complete value. Recheck with the Lean compiler.",
    ),
    Rule(
        "COR006",
        "error",
        "Lean rejected program code",
        "Lean reported an error at a retained program location in trusted mode.",
        "Use the compiler diagnostic to repair the indicated program, then rerun trusted assessment.",
    ),
    Rule(
        "COR007",
        "warning",
        "Lean diagnostic",
        "Lean reported a program warning in trusted mode, outside the dedicated linter rules.",
        "Read the compiler message and resolve the warning at its origin.",
    ),
    Rule(
        "COR008",
        "warning",
        "Repeated declaration name",
        "Two named program declarations in one file have the same qualified name.",
        "Verify the namespace and rename or combine the declarations if they denote the same object.",
        "medium",
    ),
    Rule(
        "COR009",
        "warning",
        "Value supplied by an axiom",
        "An axiom or constant supplies data without executable code.",
        "Implement the value or replace the assumption with an explicit parameter.",
        "medium",
    ),
    Rule(
        "COR010",
        "warning",
        "Likely literal type mismatch",
        "A direct value conflicts with an explicit primitive result type under standard Lean instances in source mode.",
        "Check the annotation and the intended value. A project-specific conversion or instance can make this valid. Confirm with Lean on trusted code.",
        "medium",
    ),
    Rule(
        "COR011",
        "error",
        "Lean assertion failed",
        "In trusted mode, Lean reported a false #guard or a program error in the check.",
        "Compare the expected result with the implementation. Check the input and result types, then rerun Lean on the trusted file.",
    ),
    Rule(
        "CON001",
        "info",
        "Redundant Boolean branch",
        "The branches of an ordinary conditional return the Boolean constructors true and false, in that order.",
        "Return the Boolean condition directly. For a proposition, use decide when appropriate. Check the result type in Lean.",
    ),
    Rule(
        "CON002",
        "info",
        "Immediate let return",
        "A simple let binds a value and immediately returns its name.",
        "Return the expression directly if the name adds no explanatory value.",
        "medium",
    ),
    Rule(
        "CON003",
        "warning",
        "Repeated implementation",
        "Two def or abbrev bodies in one file have identical projected token sequences at or above duplicate_tokens.",
        "Extract the shared expression or call a common definition. Keep distinct semantics explicit.",
        "medium",
    ),
    Rule(
        "CON004",
        "info",
        "Repeated import",
        "Two imports have the same module and modifiers in a file with program units.",
        "Keep one equivalent import. Preserve distinctions between public, meta and import all.",
    ),
    Rule(
        "CON005",
        "info",
        "Identical branches",
        "Both arms of an ordinary conditional contain the same atomic expression.",
        "Check for a missed case. Keep the test if it controls evaluation or has effects. Otherwise return the shared value and check for unused parameters.",
        "medium",
    ),
    Rule(
        "CON006",
        "info",
        "Redundant identity application",
        "The complete body applies Lean’s identity function to one identifier, number or literal.",
        "Return the argument directly unless id guides type inference or documents a deliberate conversion.",
        "medium",
    ),
    Rule(
        "CON007",
        "info",
        "Inverted Boolean branch",
        "The branches of an ordinary conditional return the Boolean constructors false and true, in that order.",
        "Negate the test. For a Boolean b, try !b. For a decidable proposition p, try !(decide p). Check both outcomes and preserve any effects.",
        "medium",
    ),
    Rule(
        "CON008",
        "info",
        "Repeated branch calculation",
        "An ordinary conditional repeats the same simple arithmetic operation and operands in both arms.",
        "Check for a missing case first. If the calculation really is shared and the test is safe to omit, return it once. Check both outcomes in Lean.",
        "medium",
    ),
    Rule(
        "FMT001",
        "info",
        "Trailing whitespace",
        "A retained token is followed only by whitespace before the line ends.",
        "Remove spaces or tabs at the end of this program line.",
    ),
    Rule(
        "FMT002",
        "warning",
        "Tab in Lean whitespace",
        "Whitespace separating program tokens or preceding the first token contains a tab.",
        "Use spaces outside strings and comments. Preserve the intended block indentation.",
    ),
    Rule(
        "FMT003",
        "info",
        "Long program line",
        "The last visible program token ends beyond line_length. Lines crossing proof fragments are exempt.",
        "Break the expression at an argument or operator and indent the continuation.",
    ),
    Rule(
        "FMT004",
        "info",
        "Tight operator spacing",
        "An annotation or assignment touches an adjacent token in program syntax.",
        "Separate the annotation or assignment operator from adjacent terms with spaces.",
    ),
    Rule(
        "FMT005",
        "info",
        "Missing space after separator",
        "A comma or semicolon is immediately followed by a nonclosing token.",
        "Insert one space after this comma or semicolon when another term follows.",
    ),
    Rule(
        "FMT006",
        "info",
        "Deeply indented result",
        "A single-line def or abbrev body starts at least eight spaces in on the line after an unindented declaration header.",
        "Align the result with nearby declarations. Lean's standard library uses two spaces for a body. Check that the change preserves the parse.",
        "medium",
    ),
    Rule(
        "FMT007",
        "info",
        "Long gap between definitions",
        "At least four blank lines separate adjacent unindented def or abbrev declarations, with no intervening comment or command.",
        "Use a shorter gap if these definitions belong together. If they begin distinct sections, consider explaining the new section in a comment.",
        "medium",
    ),
    Rule(
        "SEC001",
        "warning",
        "Unsafe declaration",
        "The unsafe modifier marks a trust boundary.",
        "Minimize the unsafe region and document the representation and lifetime invariants.",
    ),
    Rule(
        "SEC002",
        "warning",
        "Unchecked representation or IO escape",
        "An operation such as unsafeCast, unsafeIO, unsafeBaseIO or unsafeEIO escapes a checked interface.",
        "Prefer typed conversion or an explicit IO return type. Audit all callers of the unsafe operation.",
    ),
    Rule(
        "SEC003",
        "warning",
        "External implementation boundary",
        "An extern, implemented_by or export attribute crosses an implementation boundary.",
        "Verify the native ABI, data ownership and linkage. Document how the replacement agrees with Lean.",
    ),
    Rule(
        "SEC004",
        "warning",
        "Process execution boundary",
        "A recognized IO.Process entry point can start or replace a process.",
        "Use a fixed executable and argument array. Validate untrusted arguments and limit child privileges.",
    ),
    Rule(
        "SEC005",
        "warning",
        "Code can run during elaboration",
        "A recognized initialization, evaluation or metaprogramming command can execute outside ordinary calls.",
        "Keep builds reproducible. Isolate effects in a runtime entry point or a separately trusted tool.",
    ),
    Rule(
        "SEC006",
        "warning",
        "Bidirectional text control",
        "A Unicode bidirectional control occurs on a program line outside excluded ranges.",
        "Remove directional overrides or express intentional control characters as visible escapes.",
    ),
    Rule(
        "SEC007",
        "warning",
        "File removal boundary",
        "The implementation names an IO.FS file or directory removal operation.",
        "Constrain paths to an authorized directory and prefer recoverable operations.",
    ),
    Rule(
        "SEC008",
        "warning",
        "Dynamic code loading",
        "The implementation names a recognized plugin or dynamic library loader.",
        "Restrict the origin of native extensions and verify their identity before loading.",
    ),
    Rule(
        "CLR001",
        "info",
        "Public API lacks documentation",
        "A named public declaration lacks a documentation comment or inherit_doc marker. Examples and instances are exempt.",
        "Add a /-- ... -/ comment describing behavior, input assumptions and failure cases.",
    ),
    Rule(
        "CLR002",
        "info",
        "Inferred public result",
        "A public def or abbrev leaves its result type to inference.",
        "Consider writing an explicit result type to make the public contract easier to inspect.",
    ),
    Rule(
        "CLR003",
        "warning",
        "Many control-flow decisions",
        "The count of control-flow tokens and alternatives exceeds decisions.",
        "Name the major cases and extract independent decisions into helpers.",
        "medium",
    ),
    Rule(
        "CLR004",
        "info",
        "Long declaration",
        "The count of distinct retained program lines exceeds declaration_lines.",
        "Split separate stages into named helpers while keeping their types and invariants visible.",
    ),
    Rule(
        "CLR005",
        "info",
        "Large parameter list",
        "Explicit names in parenthesized parameter groups exceed parameters.",
        "Group related arguments in a structure or give intermediates a domain-specific name.",
        "medium",
    ),
    Rule(
        "CLR006",
        "info",
        "Unused program variable",
        "An explicit data parameter has no use in the elaborated program after proof exclusion or in the rest of its signature.",
        "Check the API and any proof dependencies before removing the parameter. Prefix an intentionally unused name with _.",
    ),
    Rule(
        "CLR007",
        "info",
        "Debug trace in a program",
        "The implementation contains a debugging trace operation.",
        "Remove temporary tracing or use a deliberately configured logging facility.",
    ),
    Rule(
        "COH001",
        "warning",
        "Local module import cycle",
        "A cycle connects matched local imports between modules that contain programs.",
        "Extract shared interfaces into a lower-level module so the dependency arrows are acyclic.",
    ),
    Rule(
        "COH002",
        "info",
        "Disconnected groups of definitions",
        "At least three groups of named definitions are disconnected, none spans half the file, and the file meets cohesion_minimum.",
        "Review whether separate groups belong in separate modules. Shared domain types may justify keeping them together.",
        "low",
    ),
    Rule(
        "COH003",
        "info",
        "Wide local dependency surface",
        "A declaration explicitly references more local definitions than dependencies allows.",
        "Group related operations behind a small interface and keep coordination code thin.",
        "medium",
    ),
    Rule(
        "COH004",
        "info",
        "Large public surface",
        "The count of named public program declarations exceeds public_limit.",
        "Keep implementation helpers private or move a coherent subset into a focused namespace.",
        "medium",
    ),
)
RULES = {r.id: r for r in CATALOG}

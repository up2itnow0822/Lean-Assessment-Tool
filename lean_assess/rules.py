"""Versioned diagnostic catalog shared by the CLI, UI and SARIF driver."""

from dataclasses import asdict, dataclass

DIMENSIONS = ("correctness", "conciseness", "formatting", "security", "clarity", "cohesion")
PREFIXES = dict(zip(("COR", "CON", "FMT", "SEC", "CLR", "COH"), DIMENSIONS, strict=True))
SEVERITIES = ("error", "warning", "info")


@dataclass(frozen=True)
class Rule:
    id: str
    severity: str
    title: str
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
        "Replace the placeholder with a value of the declared type. Exercise the affected branch.",
    ),
    Rule(
        "COR002",
        "warning",
        "Panic or unreachable path",
        "Handle the unexpected case explicitly. Return Option or Except when failure is expected.",
    ),
    Rule(
        "COR003",
        "warning",
        "Partial data access",
        "Use a checked lookup such as xs[i]? or a bound witness. Handle the missing case.",
        "medium",
    ),
    Rule(
        "COR004",
        "warning",
        "Termination left unchecked",
        "Document the stopping condition. Use structural recursion or an explicit decreasing measure.",
    ),
    Rule(
        "COR005",
        "error",
        "Incomplete syntax",
        "Close the indicated construct and supply a complete value. Recheck with the Lean compiler.",
    ),
    Rule(
        "COR006",
        "error",
        "Lean rejected program code",
        "Use the compiler diagnostic to repair the indicated program, then rerun trusted assessment.",
    ),
    Rule(
        "COR007",
        "warning",
        "Lean diagnostic",
        "Read the compiler message and resolve the warning at its origin.",
    ),
    Rule(
        "COR008",
        "warning",
        "Repeated declaration name",
        "Verify the namespace and rename or combine the declarations if they denote the same object.",
        "medium",
    ),
    Rule(
        "COR009",
        "warning",
        "Value supplied by an axiom",
        "Implement the value or replace the assumption with an explicit parameter.",
        "medium",
    ),
    Rule(
        "CON001",
        "info",
        "Redundant Boolean branch",
        "Return the Boolean condition directly. For a proposition use decide when appropriate.",
    ),
    Rule(
        "CON002",
        "info",
        "Immediate let return",
        "Return the expression directly if the name adds no explanatory value.",
        "medium",
    ),
    Rule(
        "CON003",
        "warning",
        "Repeated implementation",
        "Extract the shared expression or call a common definition. Keep distinct semantics explicit.",
        "medium",
    ),
    Rule(
        "CON004",
        "info",
        "Repeated import",
        "Keep one equivalent import. Preserve distinctions between public, meta and import all.",
    ),
    Rule(
        "CON005",
        "info",
        "Identical branches",
        "Check whether a case was missed. If intentional, replace this pure branch with its value.",
        "medium",
    ),
    Rule(
        "CON006",
        "info",
        "Redundant identity application",
        "Remove id if it does not guide type inference or document a deliberate conversion.",
        "medium",
    ),
    Rule(
        "FMT001",
        "info",
        "Trailing whitespace",
        "Remove spaces or tabs at the end of this program line.",
    ),
    Rule(
        "FMT002",
        "warning",
        "Tab in Lean whitespace",
        "Use spaces outside strings and comments. Preserve the intended block indentation.",
    ),
    Rule(
        "FMT003",
        "info",
        "Long program line",
        "Break the expression at an argument or operator and indent the continuation.",
    ),
    Rule(
        "FMT004",
        "info",
        "Tight operator spacing",
        "Separate the annotation or assignment operator from adjacent terms with spaces.",
    ),
    Rule(
        "FMT005",
        "info",
        "Missing space after separator",
        "Insert one space after this comma or semicolon when another term follows.",
    ),
    Rule(
        "SEC001",
        "warning",
        "Unsafe declaration",
        "Minimize the unsafe region and document the representation and lifetime invariants.",
    ),
    Rule(
        "SEC002",
        "warning",
        "Unchecked representation or IO escape",
        "Prefer typed conversion or an explicit IO return type. Audit all callers of the unsafe operation.",
    ),
    Rule(
        "SEC003",
        "warning",
        "External implementation boundary",
        "Verify the native ABI, data ownership and linkage. Document how the replacement agrees with Lean.",
    ),
    Rule(
        "SEC004",
        "warning",
        "Process execution boundary",
        "Use a fixed executable and argument array. Validate untrusted arguments and limit child privileges.",
    ),
    Rule(
        "SEC005",
        "warning",
        "Code can run during elaboration",
        "Keep builds reproducible. Isolate effects in a runtime entry point or a separately trusted tool.",
    ),
    Rule(
        "SEC006",
        "warning",
        "Bidirectional text control",
        "Remove directional overrides or express intentional control characters as visible escapes.",
    ),
    Rule(
        "SEC007",
        "warning",
        "File removal boundary",
        "Constrain paths to an authorized directory and prefer recoverable operations.",
    ),
    Rule(
        "SEC008",
        "warning",
        "Dynamic code loading",
        "Restrict the origin of native extensions and verify their identity before loading.",
    ),
    Rule(
        "CLR001",
        "info",
        "Public API lacks documentation",
        "Add a /-- ... -/ comment describing behavior, input assumptions and failure cases.",
    ),
    Rule(
        "CLR002",
        "info",
        "Inferred public result",
        "Consider writing an explicit result type to make the public contract easier to inspect.",
    ),
    Rule(
        "CLR003",
        "warning",
        "Many control-flow decisions",
        "Name the major cases and extract independent decisions into helpers.",
        "medium",
    ),
    Rule(
        "CLR004",
        "info",
        "Long declaration",
        "Split separate stages into named helpers while keeping their types and invariants visible.",
    ),
    Rule(
        "CLR005",
        "info",
        "Large parameter list",
        "Group related arguments in a structure or give intermediates a domain-specific name.",
        "medium",
    ),
    Rule(
        "CLR006",
        "info",
        "Unused program variable",
        "Remove the unused parameter if compatible with the API, or prefix an intentionally unused name with _.",
    ),
    Rule(
        "CLR007",
        "info",
        "Debug trace in a program",
        "Remove temporary tracing or use a deliberately configured logging facility.",
    ),
    Rule(
        "COH001",
        "warning",
        "Local module import cycle",
        "Extract shared interfaces into a lower-level module so the dependency arrows are acyclic.",
    ),
    Rule(
        "COH002",
        "info",
        "Disconnected groups of definitions",
        "Review whether separate groups belong in separate modules. Shared domain types may justify keeping them together.",
        "low",
    ),
    Rule(
        "COH003",
        "info",
        "Wide local dependency surface",
        "Group related operations behind a small interface and keep coordination code thin.",
        "medium",
    ),
    Rule(
        "COH004",
        "info",
        "Large public surface",
        "Keep implementation helpers private or move a coherent subset into a focused namespace.",
        "medium",
    ),
)
RULES = {r.id: r for r in CATALOG}

"""Command line and exit contract for local assessment and CI."""

from __future__ import annotations

import argparse
import json
import shutil
import sys
from dataclasses import replace
from pathlib import Path

from . import __version__
from .engine import assess, assess_programs
from .evidence import visible
from .inputs import read_sources
from .local_io import new_directory, read_bytes, write_new
from .policy import read_policy
from .proofs import project, project_sources
from .render import NAME, render
from .rules import CATALOG, DIMENSIONS, RULES, SEVERITIES
from .scoring import gate

FORMATS = {"text": "txt", "json": "json", "markdown": "md", "sarif": "sarif", "html": "html"}


def _score(raw: str) -> int:
    if not raw.isascii() or not raw.isdecimal() or len(raw) > 3 or int(raw) > 100:
        raise argparse.ArgumentTypeError("Expected an integer score from 0 to 100")
    return int(raw)


def _threshold(raw: str) -> tuple[str, int]:
    dimension, _, value = raw.partition("=")
    if dimension not in DIMENSIONS:
        raise argparse.ArgumentTypeError("Use a dimension such as correctness=90")
    return dimension, _score(value)


def _parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="lean-assess",
        description="Assess Lean 4 programs, excluding recognized proofs.",
        epilog="Examples: lean-assess src/   ·   lean-assess serve   ·   lean-assess rules COR001",
        allow_abbrev=False,
    )
    p.add_argument("--version", action="version", version=f"{NAME} {__version__}")
    subs = p.add_subparsers(dest="action", required=True)
    scan = subs.add_parser("scan", help="review files (default command)", allow_abbrev=False)
    scan.add_argument("paths", nargs="*", default=["."], help="files, directories, or - for stdin")
    scan.add_argument(
        "--project-root",
        metavar="DIR",
        help="anchor paths, exclusions and finding IDs to this directory without adding files",
    )
    scan.add_argument(
        "--source-root",
        metavar="DIR",
        action="append",
        default=[],
        help="match module names under a project-relative directory. Repeat for each library",
    )
    scan.add_argument("--config", type=Path, help="explicit TOML policy")
    scan.add_argument("--baseline", type=Path, help="compare with a previous JSON report")
    scan.add_argument("--format", "-f", choices=FORMATS, default="text")
    target = scan.add_mutually_exclusive_group()
    target.add_argument("--output", "-o", type=Path, help="write a new file instead of stdout")
    target.add_argument("--bundle", type=Path, help="write all five reports into a new directory")
    scan.add_argument(
        "--fail-on",
        choices=(*SEVERITIES, "never"),
        default="never",
        help="fail for this severity or higher (new findings with a baseline)",
    )
    scan.add_argument(
        "--min-score", type=_score, default=0, help="require an absolute overall score"
    )
    scan.add_argument(
        "--min-dimension",
        type=_threshold,
        action="append",
        default=[],
        metavar="NAME=N",
        help="repeat for an absolute floor per dimension",
    )
    trusted = scan.add_mutually_exclusive_group()
    trusted.add_argument(
        "--trusted-lean",
        action="store_true",
        help="TRUSTED INPUT ONLY: elaborate with Lean, which can run arbitrary code",
    )
    trusted.add_argument(
        "--trusted-lake",
        action="store_true",
        help="TRUSTED INPUT ONLY: use lake env lean in the current project",
    )
    catalog = subs.add_parser("rules", help="show the rule catalog or explain one rule")
    catalog.add_argument("id", nargs="?", help="rule identifier, e.g. COR001")
    catalog.add_argument("--json", action="store_true", help="emit machine-readable rules")
    subs.add_parser("schema", help="print the JSON Schema for v1 assessment reports")
    subs.add_parser("doctor", help="check the installation and run a source-mode self-test")
    web = subs.add_parser("serve", help="start the local, source-only review app")
    web.add_argument("--port", type=int, default=8317, help="loopback port (default 8317)")
    return p


def _doctor() -> int:
    from .web import RESOURCES

    sample = assess({"Test.lean": "def inc (n : Nat) : Nat := n + 1\ntheorem t : True := sorry"})
    if sample["summary"]["units"] != 1 or sample["summary"]["proofs_excluded"] != 1:
        raise ValueError("Source projection self-test failed")
    root = Path(__file__).parent
    for path in (
        "Bridge.lean",
        "report-v1.schema.json",
        "std-predicates.txt",
        "std-inputs.txt",
        "init-types.txt",
        "init-layouts.txt",
        "init-recursors.txt",
        "cslib-scope.txt",
        "public-names.txt",
        "keywords.txt",
        *(f"ui/{name}" for name in RESOURCES),
    ):
        if not (root / path).is_file():
            raise ValueError(f"Missing installation resource: {path}")
    print(f"{NAME} {__version__}\nSource review ready · {len(RULES)} rules · 6 dimensions")
    print(f"Python {sys.version.split()[0]}")
    for name in ("lean", "lake"):
        print(f"Optional {name}: {visible(shutil.which(name) or 'unavailable')}")
    print("Self-test passed · 1 program, 1 proof excluded. No project code executed.")
    return 0


def _catalog(args: argparse.Namespace) -> int:
    if args.id and args.id.upper() not in RULES:
        raise ValueError(f"Unknown rule: {args.id}")
    items = [RULES[args.id.upper()]] if args.id else CATALOG
    if args.json:
        print(json.dumps([x.describe() for x in items], indent=2, ensure_ascii=False))
    else:
        for r in items:
            print(f"{r.id}  {r.dimension:<14}  {r.severity:<7}  {r.title}")
            if args.id:
                print(f"Confidence: {r.confidence}\n{r.trigger}\n{r.advice}")
    return 0


def _programs(args, policy):
    sources = read_sources(args.paths, policy.exclude, args.project_root)
    if args.trusted_lean or args.trusted_lake:
        from .compiler import elaborate

        print("Trusted mode: Lean can execute source and imported code.", file=sys.stderr)
        for source in sources:
            yield project(source, elaborate(source, lake=args.trusted_lake))
    else:
        yield from project_sources(sources, policy.source_roots)


def _save(path: Path, result: dict, kind: str) -> None:
    content = render(result, kind)
    write_new(path, content)


def _scan(args: argparse.Namespace) -> int:
    policy = read_policy(args.config)
    if args.source_root:
        policy = replace(policy, source_roots=(*policy.source_roots, *args.source_root))
    if policy.source_roots and "-" in args.paths:
        raise ValueError("Source roots require files. Omit them for stdin.")
    baseline = None
    if args.baseline:
        baseline = json.loads(read_bytes(args.baseline, 256 * 1024 * 1024))
        if not isinstance(baseline, dict):
            raise ValueError("Expected a baseline JSON object")
    result = assess_programs(_programs(args, policy), policy, baseline)
    result["gate"] = gate(
        result, fail_on=args.fail_on, minimum=args.min_score, thresholds=dict(args.min_dimension)
    )
    if args.bundle:
        new_directory(args.bundle)
        for kind, ext in FORMATS.items():
            _save(args.bundle / f"report.{ext}", result, kind)
        print(f"Saved five reports in {visible(str(args.bundle))}", file=sys.stderr)
    elif args.output:
        _save(args.output, result, args.format)
    else:
        sys.stdout.write(render(result, args.format))
    for reason in result["gate"]["reasons"]:
        print(f"Gate failed: {reason}", file=sys.stderr)
    return 0 if result["gate"]["passed"] else 1


def main(argv: list[str] | None = None) -> int:
    values = list(sys.argv[1:] if argv is None else argv)
    if not values or values[0] not in {
        "serve",
        "rules",
        "doctor",
        "schema",
        "scan",
        "-h",
        "--help",
        "--version",
    }:
        values.insert(0, "scan")
    args = _parser().parse_args(values)
    try:
        if args.action == "schema":
            sys.stdout.write(
                Path(__file__).with_name("report-v1.schema.json").read_text(encoding="utf-8")
            )
            return 0
        if args.action == "doctor":
            return _doctor()
        if args.action == "rules":
            return _catalog(args)
        if args.action == "serve":
            from .web import serve

            return serve(args.port)
        return _scan(args)
    except BrokenPipeError:
        return 0
    except (ValueError, OSError, RecursionError) as exc:
        print(f"lean-assess: {visible(str(exc))}", file=sys.stderr)
        return 2

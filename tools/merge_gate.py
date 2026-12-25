"""Read-only GitHub pre-merge gate. The submitted revision must be named explicitly."""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

from lean_assess.evidence import visible

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_REPO = "up2itnow0822/Lean-Assessment-Tool"
QUERY = """query CheckSnapshot($owner:String!, $repo:String!, $number:Int!, $after:String) {
  repository(owner:$owner, name:$repo) {
    pullRequest(number:$number) {
      state isDraft headRefOid baseRefName baseRefOid mergeStateStatus mergeable reviewDecision
      repository {defaultBranchRef {name target {oid}}}
      changes: commits(first:100, after:$after) {
        totalCount pageInfo {hasNextPage endCursor}
        nodes {commit {oid comments(first:100) {
          totalCount nodes {isMinimized minimizedReason} pageInfo {hasNextPage}
        }}}
      }
      reviewThreads(first:100) {totalCount nodes {isResolved} pageInfo {hasNextPage}}
      comments(first:100) {totalCount nodes {isMinimized minimizedReason} pageInfo {hasNextPage}}
      reviews(first:100) {
        totalCount nodes {state body isMinimized minimizedReason} pageInfo {hasNextPage}
      }
      commits(last:1) {nodes {commit {oid statusCheckRollup {
        state contexts(first:100) {totalCount pageInfo {hasNextPage} nodes {
          __typename
          ... on CheckRun {status conclusion name checkSuite {app {databaseId}}}
          ... on StatusContext {context state}
        }}
      }}}}
    }
  }
}"""


def _nodes(connection: dict, label: str) -> list[dict]:
    values = connection["nodes"]
    if (
        connection["pageInfo"]["hasNextPage"] is not False
        or not isinstance(values, list)
        or type(connection["totalCount"]) is not int
        or len(values) != connection["totalCount"]
        or not all(isinstance(v, dict) for v in values)
    ):
        raise ValueError(f"Incomplete {label}. Require a fully paginated review before merging.")
    return values


def _resolved(item: dict) -> bool:
    return item["isMinimized"] is True and str(item["minimizedReason"]).lower() == "resolved"


def _on_default_branch(pr: dict) -> bool:
    branch = pr["repository"]["defaultBranchRef"]
    return (
        bool(branch["name"])
        and branch["name"] == pr["baseRefName"]
        and branch["target"]["oid"] == pr["baseRefOid"]
        and re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", pr["baseRefOid"]) is not None
    )


def _commit_feedback(pr: dict) -> list[str]:
    changes = _nodes(pr["changes"], "commits")
    if not changes or changes[-1]["commit"]["oid"] != pr["headRefOid"]:
        return ["Commit comment coverage does not reach the reviewed head"]
    oids = [change["commit"]["oid"] for change in changes]
    if len(set(oids)) != len(changes) or not all(
        re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", oid) for oid in oids
    ):
        return ["Commit evidence has missing or repeated identifiers"]
    for change in changes:
        comments = _nodes(change["commit"]["comments"], "commit comments")
        if any(not _resolved(item) for item in comments):
            return ["Unresolved commit comments"]
    return []


def _feedback(pr: dict) -> list[str]:
    failures = []
    if any(item["isResolved"] is not True for item in _nodes(pr["reviewThreads"], "threads")):
        failures.append("Unresolved review threads")
    if any(not _resolved(item) for item in _nodes(pr["comments"], "comments")):
        failures.append("Unresolved conversation comments")
    failures.extend(_commit_feedback(pr))
    for review in _nodes(pr["reviews"], "reviews"):
        if review["state"] not in {"APPROVED", "COMMENTED", "DISMISSED", "CHANGES_REQUESTED"}:
            failures.append("Pending or unknown review")
        if (review["body"].strip() or review["state"] == "CHANGES_REQUESTED") and not _resolved(
            review
        ):
            failures.append("Unresolved review text")
    return failures


def _green(check: dict) -> bool:
    if check["__typename"] == "CheckRun":
        return check["status"] == "COMPLETED" and check["conclusion"] == "SUCCESS"
    if check["__typename"] == "StatusContext":
        return check["state"] == "SUCCESS"
    return False


def _check_runs(checks: list[dict]) -> set[tuple[str, int | None]]:
    return {
        (c["name"], ((c.get("checkSuite") or {}).get("app") or {}).get("databaseId"))
        for c in checks
        if c["__typename"] == "CheckRun"
    }


def _checks(commit: dict, expected: str, required: list[dict]) -> list[str]:
    if commit["oid"] != expected:
        return ["Last commit differs from the reviewed head"]
    rollup = commit["statusCheckRollup"]
    if not rollup or rollup["state"] != "SUCCESS":
        return ["Checks are missing or the aggregate is not successful"]
    checks = _nodes(rollup["contexts"], "checks")
    if not checks or not all(_green(item) for item in checks):
        return ["Every individual check must finish with SUCCESS"]
    names = _check_runs(checks)
    if not required or any((r["context"], r["app_id"]) not in names for r in required):
        return ["Required check from its configured GitHub App is missing"]
    return []


def evaluate(pr: dict, expected: str, required: list[dict]) -> list[str]:
    """Fail closed on partial data, nulls, pending states and stale heads."""
    try:
        if (
            not re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", expected)
            or pr["headRefOid"] != expected
        ):
            return ["PR head differs from the reviewed full SHA"]
        if pr["state"] != "OPEN" or pr["isDraft"] is not False or not _on_default_branch(pr):
            return ["Only open, ready PRs targeting the current default branch are eligible"]
        failures = []
        if pr["mergeable"] != "MERGEABLE" or pr["mergeStateStatus"] != "CLEAN":
            failures.append("Merge state is not clean")
        if pr["reviewDecision"] not in {None, "APPROVED"}:
            failures.append("Review is required or changes were requested")
        failures.extend(_feedback(pr))
        (commit,) = pr["commits"]["nodes"]
        failures.extend(_checks(commit["commit"], expected, required))
        return failures
    except (KeyError, TypeError, AttributeError, IndexError, ValueError) as exc:
        return [f"Missing or incomplete GitHub evidence ({exc})"]


def collect_changes(load: Callable[[str | None], dict]) -> dict:
    """Read every commit while the PR, review and check snapshot stays fixed."""
    cursor = None
    cursors: set[str] = set()
    rows: list[dict] = []
    snapshot = None
    count = None
    while True:
        page = load(cursor).copy()
        changes = page.pop("changes")
        if snapshot is None:
            snapshot, count = page, changes["totalCount"]
        if page != snapshot or type(count) is not int or changes["totalCount"] != count:
            raise ValueError("PR changed during commit review")
        batch = changes["nodes"]
        if not isinstance(batch, list) or not batch or len(rows) + len(batch) > count:
            raise ValueError("Invalid commit page")
        rows.extend(batch)
        info = changes["pageInfo"]
        if info["hasNextPage"] is False:
            complete = changes | {"nodes": rows}
            _nodes(complete, "commits")
            return page | {"changes": complete}
        cursor = _next_cursor(info, cursors)
        cursors.add(cursor)


def _next_cursor(info: dict, visited: set[str]) -> str:
    cursor = info["endCursor"]
    if (
        info["hasNextPage"] is not True
        or not isinstance(cursor, str)
        or not cursor
        or cursor in visited
    ):
        raise ValueError("Missing or repeated commit cursor")
    return cursor


def _page(command: list[str], cursor: str | None) -> dict:
    result = subprocess.run(
        command + (["-f", "after=" + cursor] if cursor else []),
        check=True,
        timeout=45,
        capture_output=True,
        text=True,
    )
    response = json.loads(result.stdout)
    if not isinstance(response, dict) or response.get("errors"):
        raise ValueError("GitHub returned errors")
    pr = response["data"]["repository"]["pullRequest"]
    if not isinstance(pr, dict):
        raise ValueError("Missing pull request")
    return pr


def fetch(repo: str, number: int) -> dict:
    gh = shutil.which("gh")
    if not gh:
        raise ValueError("GitHub CLI is required")
    if number < 1 or not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo):
        raise ValueError("Use OWNER/REPO and a positive PR number")
    owner, name = repo.split("/")
    command = [
        gh,
        "api",
        "graphql",
        "-f",
        "query=" + QUERY,
        "-f",
        "owner=" + owner,
        "-f",
        "repo=" + name,
        "-F",
        f"number={number}",
    ]
    return collect_changes(lambda cursor: _page(command, cursor))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pr", type=int)
    parser.add_argument("--head", required=True, help="Exact reviewed full Git object ID")
    parser.add_argument("--repo", default=DEFAULT_REPO)
    args = parser.parse_args()
    try:
        config = json.loads((ROOT / ".github/branch-protection.json").read_text())
        pr = fetch(args.repo, args.pr)
        failures = evaluate(pr, args.head, config["required_status_checks"]["checks"])
    except (OSError, KeyError, ValueError, TypeError, subprocess.SubprocessError) as exc:
        print(f"Blocked. Could not verify GitHub evidence ({type(exc).__name__}).", file=sys.stderr)
        return 2
    if failures:
        for reason in failures:
            print("Blocked. " + visible(reason), file=sys.stderr)
        return 1
    print(f"Eligible for merge at {args.head}. This check performed no writes.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

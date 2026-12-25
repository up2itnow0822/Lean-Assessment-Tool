"""Exercise the user's merge rules on complete and incomplete evidence snapshots."""

import json
import unittest

from tools.merge_gate import DEFAULT_REPO, ROOT, collect_changes, evaluate

SHA = "a" * 40
CONFIG = json.loads((ROOT / ".github/branch-protection.json").read_text())
REQUIRED = CONFIG["required_status_checks"]["checks"]


def connection(*rows):
    return {"nodes": list(rows), "totalCount": len(rows), "pageInfo": {"hasNextPage": False}}


def snapshot(sha=SHA):
    run = {
        "__typename": "CheckRun",
        "name": "build",
        "checkSuite": {"app": {"databaseId": 15368}},
        "status": "COMPLETED",
        "conclusion": "SUCCESS",
    }
    status = {"__typename": "StatusContext", "context": "additional", "state": "SUCCESS"}
    rollup = {"state": "SUCCESS", "contexts": connection(run, status)}
    commit = {"oid": sha, "statusCheckRollup": rollup}
    return {
        "state": "OPEN",
        "isDraft": False,
        "headRefOid": sha,
        "baseRefName": "main",
        "baseRefOid": "b" * 40,
        "repository": {"defaultBranchRef": {"name": "main", "target": {"oid": "b" * 40}}},
        "changes": connection({"commit": {"oid": sha, "comments": connection()}}),
        "mergeStateStatus": "CLEAN",
        "mergeable": "MERGEABLE",
        "reviewDecision": None,
        "reviewThreads": connection({"isResolved": True}),
        "comments": connection(),
        "reviews": connection({"state": "APPROVED", "body": ""}),
        "commits": connection({"commit": commit}),
    }


def last(pr):
    return pr["commits"]["nodes"][0]["commit"]


def blocks(pr):
    return bool(evaluate(pr, SHA, REQUIRED))


class MergeTests(unittest.TestCase):
    def test_workflow_and_gate_match_the_public_repository(self):
        self.assertEqual(DEFAULT_REPO, "up2itnow0822/Lean-Assessment-Tool")
        self.assertEqual(REQUIRED, [{"context": "build", "app_id": 15368}])
        workflow = (ROOT / ".github/workflows/verify.yml").read_text()
        self.assertIn("jobs:\n  build:\n", workflow)
        self.assertIn("  pull_request:\n  workflow_dispatch:", workflow)
        self.assertIn("permissions:\n  contents: read", workflow)
        self.assertNotIn("pull_request_target", workflow)
        self.assertIn("persist-credentials: false", workflow)
        pr = snapshot()
        run = last(pr)["statusCheckRollup"]["contexts"]["nodes"][0]
        run["checkSuite"]["app"]["databaseId"] = 1
        self.assertTrue(blocks(pr))

    def test_explicitly_green_head_and_resolved_comments(self):
        self.assertTrue(CONFIG["enforce_admins"])
        self.assertTrue(CONFIG["required_conversation_resolution"])
        self.assertTrue(CONFIG["required_status_checks"]["strict"])
        self.assertFalse(CONFIG["allow_deletions"])
        for sha in (SHA, "1" * 64):
            pr = snapshot(sha)
            pr["comments"] = connection({"isMinimized": True, "minimizedReason": "resolved"})
            self.assertEqual(evaluate(pr, sha, REQUIRED), [])

    def test_live_default_and_base_revision(self):
        pr = snapshot()
        default = pr["repository"]["defaultBranchRef"]
        default["name"] = "build/lean-code-assesser"
        self.assertTrue(blocks(pr))
        pr["baseRefName"] = default["name"]
        self.assertFalse(blocks(pr))
        default["target"]["oid"] = "c" * 40
        self.assertTrue(blocks(pr))
        default["target"]["oid"] = pr["baseRefOid"] = None
        self.assertTrue(blocks(pr))
        self.assertTrue(blocks(snapshot() | {"repository": {"defaultBranchRef": None}}))

    def test_commit_comments_must_be_complete_and_resolved(self):
        old = {"commit": {"oid": "c" * 40, "comments": connection()}}
        pr = snapshot()
        last_change = pr["changes"]["nodes"][0]
        pr["changes"] = connection(old, last_change)
        self.assertFalse(blocks(pr))
        for change in (old, last_change):
            discussion = {"isMinimized": False, "minimizedReason": None}
            change["commit"]["comments"] = connection(discussion)
            self.assertTrue(blocks(pr))
            discussion.update(isMinimized=True, minimizedReason="outdated")
            self.assertTrue(blocks(pr))
            discussion.update(minimizedReason="resolved")
            self.assertFalse(blocks(pr))
            change["commit"]["comments"]["pageInfo"]["hasNextPage"] = True
            self.assertTrue(blocks(pr))
            change["commit"]["comments"] = connection()
        self.assertTrue(blocks(pr | {"changes": connection(old)}))
        self.assertTrue(blocks(pr | {"changes": connection()}))

    def test_stale_or_incomplete_head(self):
        for key, invalid in (
            ("state", "CLOSED"),
            ("isDraft", True),
            ("baseRefName", "other"),
            ("headRefOid", "b" * 40),
            ("reviewDecision", "REVIEW_REQUIRED"),
            ("reviewDecision", "CHANGES_REQUESTED"),
            ("mergeable", "UNKNOWN"),
            ("mergeStateStatus", "DIRTY"),
            ("mergeStateStatus", "BEHIND"),
        ):
            self.assertTrue(blocks(snapshot() | {key: invalid}), key)
        self.assertTrue(evaluate(snapshot(), "aaaa", REQUIRED))
        self.assertTrue(blocks(None))
        pr = snapshot()
        last(pr)["oid"] = "b" * 40
        self.assertTrue(blocks(pr))

    def test_disallowed_check_outcomes(self):
        for value in ("SKIPPED", "FAILURE", "CANCELLED", "NEUTRAL", "TIMED_OUT", "STALE", None):
            pr = snapshot()
            last(pr)["statusCheckRollup"]["contexts"]["nodes"][0]["conclusion"] = value
            self.assertTrue(blocks(pr))
        for name, value in [("status", "IN_PROGRESS"), ("name", "unrelated"), ("checkSuite", None)]:
            pr = snapshot()
            last(pr)["statusCheckRollup"]["contexts"]["nodes"][0][name] = value
            self.assertTrue(blocks(pr))
        pr = snapshot()
        last(pr)["statusCheckRollup"]["contexts"]["nodes"][1]["state"] = "PENDING"
        self.assertTrue(blocks(pr))

    def test_no_missing_or_partial_evidence(self):
        for value in [None, {"state": "SUCCESS", "contexts": connection()}, {"state": "PENDING"}]:
            pr = snapshot()
            last(pr)["statusCheckRollup"] = value
            self.assertTrue(blocks(pr))
        for name in ["reviewThreads", "reviews", "comments", "changes"]:
            for change in (
                {"pageInfo": {"hasNextPage": True}},
                {"totalCount": 77},
                {"nodes": None},
            ):
                pr = snapshot()
                pr[name].update(change)
                self.assertTrue(blocks(pr))
        pr = snapshot()
        last(pr)["statusCheckRollup"]["contexts"]["pageInfo"]["hasNextPage"] = True
        self.assertTrue(blocks(pr))

    def test_all_comments_resolved_including_general_comments(self):
        unresolved = {"isMinimized": False, "minimizedReason": None}
        for name, value in [
            ("reviewThreads", {"isResolved": False}),
            ("comments", unresolved),
            ("comments", {"isMinimized": True, "minimizedReason": "outdated"}),
            ("reviews", {"state": "PENDING", "body": ""}),
            ("reviews", {"state": "CHANGES_REQUESTED", "body": "", **unresolved}),
            ("reviews", {"state": "APPROVED", "body": "Check this.", **unresolved}),
        ]:
            self.assertTrue(blocks(snapshot() | {name: connection(value)}))


def pages(count=201):
    results = []
    for start in range(0, count, 100):
        pr = snapshot()
        end = min(start + 100, count)
        pr["changes"] = {
            "totalCount": count,
            "pageInfo": {"hasNextPage": end < count, "endCursor": str(end)},
            "nodes": [
                {"commit": {"oid": SHA if i == count else f"{i:040x}", "comments": connection()}}
                for i in range(start + 1, end + 1)
            ],
        }
        results.append(pr)
    return results


def read_pages(series):
    by_cursor = {(str(i * 100) if i else None): page for i, page in enumerate(series)}
    return collect_changes(by_cursor.__getitem__)


class CommitPages(unittest.TestCase):
    def test_check_all_commits_across_pages(self):
        series = pages()
        pr = read_pages(series)
        self.assertFalse(blocks(pr))
        self.assertEqual(len(pr["changes"]["nodes"]), 201)
        self.assertEqual(
            pr["changes"]["nodes"], [row for item in series for row in item["changes"]["nodes"]]
        )

    def test_earliest_middle_and_latest_comments(self):
        for i in (0, 1, 2):
            with self.subTest(page=i):
                series = pages()
                comment = {"isMinimized": False, "minimizedReason": None}
                series[i]["changes"]["nodes"][0]["commit"]["comments"] = connection(comment)
                self.assertTrue(blocks(read_pages(series)))

    def test_inconsistent_or_partial_snapshots(self):
        for key, value in (
            ("headRefOid", "d" * 40),
            ("baseRefOid", "c" * 40),
            ("isDraft", True),
            ("comments", connection({"isMinimized": False})),
            ("reviewDecision", "CHANGES_REQUESTED"),
        ):
            series = pages()
            series[1][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                read_pages(series)
        for change in (
            {"totalCount": 202},
            {"pageInfo": {"hasNextPage": False}},
            {"nodes": []},
            {"pageInfo": {"hasNextPage": True, "endCursor": "100"}},
            {"pageInfo": {"hasNextPage": True, "endCursor": None}},
        ):
            series = pages()
            series[1]["changes"].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                read_pages(series)

    def test_duplicate_commit_cannot_substitute_for_missing_page_entry(self):
        series = pages(102)
        series[1]["changes"]["nodes"][0] = series[0]["changes"]["nodes"][0]
        self.assertTrue(blocks(read_pages(series)))

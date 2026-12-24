"""Live localhost tests use a real server and real HTTP requests."""

import http.client
import json
import threading
import unittest

from lean_assess.web import UI, Handler, ReviewServer


class LocalAppTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = ReviewServer(("127.0.0.1", 0), Handler)
        cls.port = cls.server.server_port
        cls.worker = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.worker.start()
        cls.headers = {
            "Origin": f"http://127.0.0.1:{cls.port}",
            "X-Lean-Assess": "source",
            "Content-Type": "application/json",
        }

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.worker.join(5)
        cls.server.server_close()

    def fetch(self, path, payload=None, headers=None):
        connection = http.client.HTTPConnection("127.0.0.1", self.port, timeout=10)
        self.addCleanup(connection.close)
        body = json.dumps(payload) if payload is not None else None
        connection.request("POST" if body else "GET", path, body, headers or self.headers)
        res = connection.getresponse()
        return res.status, res.read().decode("utf-8")

    def test_live_review(self):
        self.assertEqual(self.fetch("/health"), (200, "ready"))
        self.assertIn("New assessment", self.fetch("/")[1])
        program = {
            "files": {"A.lean": "def x : Nat := sorry", "B.lean": "theorem h : True := sorry"}
        }
        status, body = self.fetch("/assess", program)
        self.assertEqual(status, 200)
        result = json.loads(body)
        self.assertEqual(result["summary"]["units"], 1)
        self.assertEqual(result["summary"]["proofs_excluded"], 1)
        self.assertEqual(result["mode"], "source")
        self.assertIn("connect-src 'none'", self.fetch("/report", program)[1])
        self.assertIn("connect-src 'none'", self.fetch("/sample")[1])

    def test_directory_request_contract(self):
        project = {"files": {"A/Basic.lean": "def a := 4"}, "project": True}
        self.assertEqual(self.fetch("/assess", project)[0], 200)
        self.assertEqual(self.fetch("/report", project)[0], 200)
        for route in ("/assess", "/report", "/source.zip"):
            bad = project | {"files": {"app/X.lean": "x", "App/Y.lean": "y"}}
            self.assertEqual(self.fetch(route, bad)[0], 400)
            self.assertEqual(self.fetch(route, project | {"trusted": True})[0], 400)
            for body in (
                '{"files":{"Lib/A.lean":"x","Lib/A.lean":"y"},"project":true}',
                '{"files":{"Lib/A.lean":"x"},"project":false,"project":true}',
            ):
                connection = http.client.HTTPConnection("127.0.0.1", self.port, timeout=10)
                self.addCleanup(connection.close)
                connection.request("POST", route, body, self.headers)
                self.assertEqual(connection.getresponse().status, 400)

    def test_saved_report_reader_is_client_only(self):
        status, html = self.fetch("/")
        self.assertEqual(status, 200)
        start = '<script type="application/json" id="boot">'
        data = json.loads(html.split(start, 1)[1].split("</script>", 1)[0])
        contract = UI.parent / "report-v1.schema.json"
        self.assertEqual(data["contract"], json.loads(contract.read_text(encoding="utf-8")))
        self.assertIn("function parseReport(", html)
        self.assertIn(0x110000, data["unassigned"])
        self.assertIn("function unassignedOnServer(", html)
        self.assertIn("connect-src 'self'", html)
        self.assertNotIn("unsafe-eval", html)
        standalone = self.fetch("/sample")[1]
        self.assertNotIn("function parseReport(", standalone)
        self.assertNotIn("function unassignedOnServer(", standalone)
        self.assertNotIn('"unassigned":', standalone)
        self.assertNotIn("function checkScores(", standalone)
        self.assertNotIn('"contract":', standalone)
        self.assertIn("connect-src 'none'", standalone)
        # The saved data is never a new server request or assessment option.
        self.assertEqual(self.fetch("/open", data["report"])[0], 404)
        for route in ("/assess", "/report", "/source.zip"):
            self.assertEqual(self.fetch(route, data["report"])[0], 400)

    def test_boundaries(self):
        payload = {"files": {"Data.lean": "def x := 3"}}
        for change in (
            {"Origin": "https://example.org"},
            {"Host": "example.org"},
            {"X-Lean-Assess": "trusted"},
            {"Content-Type": "text/plain"},
        ):
            status, _ = self.fetch("/assess", payload, {**self.headers, **change})
            self.assertEqual(status, 403)
            self.assertEqual(self.fetch("/source.zip", payload, {**self.headers, **change})[0], 403)
        for bad in (
            {"files": {"../a.lean": "abc"}},
            {"files": {}},
            {"files": {"file.lean": 42}},
            {**payload, "trusted": True},
            {"files": {"a.lean": "\0"}},
        ):
            self.assertEqual(self.fetch("/assess", bad)[0], 400)
        self.assertEqual(self.fetch("/private")[0], 404)
        # Check early refusal before transmitting a large request body.
        too_big = {**self.headers, "Content-Length": str(2**21 + 1)}
        self.assertEqual(self.fetch("/assess", {}, too_big)[0], 413)

    def test_stateless_comparison(self):
        submitted = {"files": {"A.lean": "def a : Nat := sorry"}}
        first = json.loads(self.fetch("/assess", submitted)[1])
        prior = {
            "overall": first["score"]["overall"],
            "observations": {
                "A.lean": [[d["fingerprint"], d["rule"], d["line"]] for d in first["findings"]]
            },
        }
        revised = {"files": {"A.lean": "def a : Nat := 2"}, "previous": prior}
        status, response = self.fetch("/assess", revised)
        self.assertEqual(status, 200)
        report = json.loads(response)
        self.assertEqual(report["comparison"]["resolved"], 1)
        self.assertEqual(report["comparison"]["retained"], 1)
        self.assertEqual(self.fetch("/report", revised)[0], 200)
        self.assertIsNone(json.loads(self.fetch("/assess", submitted)[1])["comparison"])
        for bad in (
            None,
            {},
            {**prior, "trusted": True},
            {**prior, "overall": True},
            {**prior, "observations": {}},
            {**prior, "observations": {"A.lean": [["bad", "COR001", 1]]}},
            {**prior, "observations": {"A.lean": ["payload"]}},
        ):
            self.assertEqual(self.fetch("/assess", {**revised, "previous": bad})[0], 400)

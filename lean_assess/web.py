"""Loopback source review. No filesystem paths, profile settings or execution flags in requests."""

from __future__ import annotations

import base64
import hashlib
import json
import zipfile
from http.server import BaseHTTPRequestHandler, HTTPServer
from io import BytesIO
from pathlib import Path

from . import __version__
from .comparison import EditorSummary
from .engine import SCHEMA, assess
from .evidence import MAX_FILE_FINDINGS, visible
from .inputs import SKIP
from .policy import Policy
from .rules import CATALOG
from .scoring import CONFIDENCE, COST
from .syntax import NAMED_PROGRAMS
from .working_copy import check_labels, unassigned_boundaries

UI = Path(__file__).with_name("ui")
MAX_REQUEST = 2 * 1024 * 1024
LIVE_SCRIPTS = ("integrity", "report", "selection")
SCRIPTS = ("common", "policy", "pages", "programs", "table", "revision", *LIVE_SCRIPTS, "app")
RESOURCES = ("index.html", "style.css", "demo.lean", *(f"{name}.js" for name in SCRIPTS))


def _encoded(data: dict) -> str:
    return (
        json.dumps(data, ensure_ascii=True, separators=(",", ":"))
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("&", "\\u0026")
    )


def page(report: dict, *, interactive: bool = False) -> str:
    template = (UI / "index.html").read_text(encoding="utf-8")
    style = (UI / "style.css").read_text(encoding="utf-8")
    scripts = [
        (UI / f"{name}.js").read_text(encoding="utf-8")
        for name in SCRIPTS
        if interactive or name not in LIVE_SCRIPTS
    ]
    js = "\n".join(scripts)
    digest = base64.b64encode(hashlib.sha256(js.encode()).digest()).decode("ascii")
    state = {
        "report": report,
        "interactive": interactive,
        "version": __version__,
        "rules": [r.describe() for r in CATALOG],
        "costs": COST,
        "confidence": CONFIDENCE,
    }
    if interactive:
        state["contract"] = json.loads((UI.parent / "report-v1.schema.json").read_text("utf-8"))
        state["skipDirectories"] = sorted(SKIP)
        state["namedPrograms"] = sorted(NAMED_PROGRAMS)
        state["unassigned"] = unassigned_boundaries()
    connect = "'self'" if interactive else "'none'"
    return (
        template.replace("{{HASH}}", digest)
        .replace("{{CONNECT}}", connect)
        .replace("/* BUNDLED_CSS */", style)
        .replace("/* BUNDLED_JS */", js)
        .replace('{"bundlePlaceholder":true}', _encoded(state))
    )


def _inputs(payload: dict) -> dict[str, str]:
    if (
        not isinstance(payload, dict)
        or "files" not in payload
        or payload.keys() - {"files", "previous", "project"}
    ):
        raise ValueError("Supply source files and optional project or revision information")
    if "project" in payload and payload["project"] is not True:
        raise ValueError("Invalid project selection")
    files = payload["files"]
    if not isinstance(files, dict) or not 1 <= len(files) <= 100:
        raise ValueError("Select between 1 and 100 files")
    for name, text in files.items():
        _validate_file(name, text, project="project" in payload)
    if "project" in payload:
        check_labels(files, project=True)
    return files


def _prior_item(name: str, row: list) -> dict:
    # The common comparison validator checks all four values before matching.
    if not isinstance(row, list) or len(row) not in (3, 4):
        raise ValueError("Malformed prior observation")
    fp, rule, line = row[:3]
    item = {"path": name, "fingerprint": fp, "rule": rule, "line": line}
    if len(row) == 4:
        item["move_key"] = row[3]
    return item


def _previous(previous: dict, files: dict[str, str]) -> dict:
    """Only accept prior locations on this same set of files. No configuration or source."""
    if not isinstance(previous, dict) or set(previous) != {"overall", "observations"}:
        raise ValueError("Expected the previous score and observations")
    observations = previous["observations"]
    if not isinstance(observations, dict) or observations.keys() != files.keys():
        raise ValueError("Revise the same set of files or start a new assessment")
    findings = []
    for name, rows in observations.items():
        if not isinstance(rows, list) or len(rows) > MAX_FILE_FINDINGS:
            raise ValueError("Malformed revision summary")
        findings.extend(_prior_item(name, row) for row in rows)
    return EditorSummary(
        schema=SCHEMA,
        mode="source",
        policy=Policy().describe(),
        score={"overall": previous["overall"]},
        files=[{"path": name} for name in files],
        findings=findings,
    )


def _review(payload: dict) -> dict:
    files = _inputs(payload)
    prior = _previous(payload["previous"], files) if "previous" in payload else None
    return assess(files, baseline=prior)


def _validate_file(name: str, text: str, *, project: bool) -> None:
    if not isinstance(text, str) or "\0" in text:
        raise ValueError("Each file must contain Lean text without NUL characters")
    if not project and not text.strip():
        raise ValueError("Each file must contain nonempty Lean text")
    if (
        not isinstance(name, str)
        or not name.endswith(".lean")
        or len(name) > 240
        or visible(name) != name
    ):
        raise ValueError("Use a valid .lean filename")
    if "\\" in name or any(p in {"", ".", ".."} for p in name.split("/")):
        raise ValueError("Use a relative file label")
    text.encode("utf-8")
    name.encode("utf-8")


def _unique_keys(entries: list[tuple[str, object]]) -> dict:
    result = dict(entries)
    if len(result) != len(entries):
        raise ValueError("Duplicate file or field name in request")
    return result


def source_archive(payload: dict) -> bytes:
    """Return exactly the submitted text on explicit request, without writing a project."""
    files = _inputs(payload)
    if "previous" in payload:
        raise ValueError("Only source files can be saved")
    if "project" not in payload:
        check_labels(files, project=False)
    data = BytesIO()
    with zipfile.ZipFile(data, "w", compression=zipfile.ZIP_STORED) as archive:
        for name in sorted(files):
            info = zipfile.ZipInfo(name)
            info.create_system = 3
            info.external_attr = 0o100600 << 16
            archive.writestr(info, files[name].encode("utf-8"))
    return data.getvalue()


class ReviewServer(HTTPServer):
    def get_request(self):
        client, address = super().get_request()
        client.settimeout(10)
        return client, address


class Handler(BaseHTTPRequestHandler):
    server_version = "LeanAssesser"
    sys_version = ""

    def log_message(self, format, *args):
        # Do not echo user-controlled URLs, request data or source.
        return

    def _valid_host(self) -> bool:
        if not isinstance(self.server, ReviewServer):
            return False
        port = self.server.server_port
        return self.headers.get_all("Host", []) in ([f"127.0.0.1:{port}"], [f"localhost:{port}"])

    def _reply(self, status: int, data: str | bytes, content_type: str = "text/plain") -> None:
        self.send_response(status)
        if isinstance(data, str):
            body = data.encode("utf-8")
            content_type += "; charset=utf-8"
        else:
            body = data
            self.send_header("Content-Disposition", 'attachment; filename="LeanWorkingCopy.zip"')
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Security-Policy", "frame-ancestors 'none'")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if not self._valid_host():
            self._reply(403, "Local requests only")
        elif self.path == "/health":
            self._reply(200, "ready")
        elif self.path in {"/", "/sample"}:
            sample = (UI / "demo.lean").read_text(encoding="utf-8")
            self._reply(
                200,
                page(assess({"Parcel.lean": sample}), interactive=self.path == "/"),
                "text/html",
            )
        else:
            self._reply(404, "Unknown route")

    def _allowed(self) -> bool:
        return (
            self._valid_host()
            and self.headers.get("Origin") == f"http://{self.headers['Host']}"
            and self.headers.get("X-Lean-Assess") == "source"
            and self.headers.get_content_type() == "application/json"
            and not self.headers.get("Transfer-Encoding")
        )

    def do_POST(self):
        if self.path not in {"/assess", "/report", "/source.zip"}:
            self._reply(404, "Unknown route")
            return
        if not self._allowed():
            self._reply(403, "Only same-origin source reviews are accepted")
            return
        raw = self.headers.get_all("Content-Length", [])
        if len(raw) != 1 or not raw[0].isascii() or not raw[0].isdigit() or len(raw[0]) > 8:
            self._reply(400, "Invalid length")
            return
        length = int(raw[0])
        if length > MAX_REQUEST:
            self._reply(413, "Use the CLI for requests above 2 MiB")
            return
        try:
            payload = json.loads(
                self.rfile.read(length).decode("utf-8"), object_pairs_hook=_unique_keys
            )
            if self.path == "/source.zip":
                self._reply(200, source_archive(payload), "application/zip")
                return
            result = _review(payload)
            if self.path == "/report":
                self._reply(200, page(result), "text/html")
            else:
                self._reply(200, json.dumps(result, ensure_ascii=True), "application/json")
        except (ValueError, RecursionError) as exc:
            self._reply(400, visible(str(exc))[:240])


def serve(port: int) -> int:
    if not 0 <= port <= 65535:
        raise ValueError("Port must be between 0 and 65535")
    with ReviewServer(("127.0.0.1", port), Handler) as server:
        print(f"Lean Assessment Tool · http://127.0.0.1:{server.server_port}/", flush=True)
        print("Local source mode. Press Ctrl+C to stop.", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            return 0
    return 0

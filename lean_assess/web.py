"""Loopback source review. No filesystem paths, profile settings or execution flags in requests."""

from __future__ import annotations

import base64
import hashlib
import json
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path

from . import __version__
from .engine import assess
from .evidence import visible
from .rules import CATALOG
from .scoring import CONFIDENCE, COST

UI = Path(__file__).with_name("ui")
MAX_REQUEST = 2 * 1024 * 1024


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
        (UI / f"{name}.js").read_text(encoding="utf-8") for name in ("common", "table", "app")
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
    connect = "'self'" if interactive else "'none'"
    return (
        template.replace("{{HASH}}", digest)
        .replace("{{CONNECT}}", connect)
        .replace("/* BUNDLED_CSS */", style)
        .replace("/* BUNDLED_JS */", js)
        .replace('{"bundlePlaceholder":true}', _encoded(state))
    )


def _inputs(payload: dict) -> dict[str, str]:
    if not isinstance(payload, dict) or set(payload) != {"files"}:
        raise ValueError("Supply only a files object")
    files = payload["files"]
    if not isinstance(files, dict) or not 1 <= len(files) <= 100:
        raise ValueError("Select between 1 and 100 files")
    for name, text in files.items():
        _validate_file(name, text)
    return files


def _validate_file(name: str, text: str) -> None:
    if not isinstance(text, str) or "\0" in text or not text.strip():
        raise ValueError("Each file must contain nonempty Lean text")
    if not name.endswith(".lean") or len(name) > 240 or visible(name) != name:
        raise ValueError("Use a valid .lean filename")
    if "\\" in name or any(p in {"", ".", ".."} for p in name.split("/")):
        raise ValueError("Use a relative file label")
    text.encode("utf-8")
    name.encode("utf-8")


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

    def _reply(self, status: int, data: str, content_type: str = "text/plain") -> None:
        body = data.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", content_type + "; charset=utf-8")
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
        if self.path not in {"/assess", "/report"}:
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
            result = assess(_inputs(json.loads(self.rfile.read(length).decode("utf-8"))))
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
        print(f"Lean Code Assesser · http://127.0.0.1:{server.server_port}/", flush=True)
        print("Local source mode. Press Ctrl+C to stop.", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            return 0
    return 0

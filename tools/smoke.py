"""Build a wheel without network access and exercise it outside the source tree."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import venv
import zipfile
from email.parser import BytesParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ENV = {k: v for k, v in os.environ.items() if k not in {"PYTHONPATH", "PYTHONHOME", "VIRTUAL_ENV"}}
ENV.update(PIP_NO_INDEX="1", PIP_DISABLE_PIP_VERSION_CHECK="1", PYTHONNOUSERSITE="1")


def run(wd: Path, cmd: list, *, expected: int = 0, stdin: str | None = None) -> str:
    result = subprocess.run(
        cmd,
        input=stdin,
        capture_output=True,
        cwd=wd,
        env=ENV,
        timeout=120,
        encoding="utf-8",
        check=False,
    )
    if result.returncode != expected:
        raise ValueError(
            f"{Path(cmd[0]).name} exited {result.returncode}, expected {expected}. "
            f"{result.stderr[-500:]} {result.stdout[-250:]}"
        )
    return result.stdout


def check_license(wheel: Path) -> None:
    """Check the wheel's SPDX expression and the actual distribution notices."""
    with zipfile.ZipFile(wheel) as z:
        (metadata,) = [n for n in z.namelist() if n.endswith(".dist-info/METADATA")]
        headers = BytesParser().parsebytes(z.read(metadata), headersonly=True)
        if headers.get_all("License-Expression") != ["Apache-2.0"]:
            raise ValueError("Missing or ambiguous Apache license in package metadata")
        prefix = metadata.removesuffix("METADATA") + "licenses/"
        for name in ("LICENSE", "NOTICE.md"):
            if (
                name not in headers.get_all("License-File", [])
                or z.read(prefix + name) != (ROOT / name).read_bytes()
            ):
                raise ValueError("Wheel must include the repository copy of " + name)


def install(wd: Path) -> Path:
    run(wd, [sys.executable, "-m", "pip", "wheel", "--no-deps", "--no-build-isolation", str(ROOT)])
    (wheel,) = wd.glob("lean_code_assesser-*.whl")
    check_license(wheel)
    print("Built", wheel.name, "with the Apache-2.0 license and notice")
    destination = wd / "isolated"
    venv.EnvBuilder(with_pip=True).create(destination)
    directory = destination / ("Scripts" if os.name == "nt" else "bin")
    python = directory / ("python.exe" if os.name == "nt" else "python")
    run(wd, [python, "-m", "pip", "install", "--no-deps", wheel])
    run(wd, [python, "-m", "pip", "check"])
    return directory / ("lean-assess.exe" if os.name == "nt" else "lean-assess")


def exercise(wd: Path, command: Path) -> None:
    print(run(wd, [command, "doctor"]).strip())
    run(wd, [command, "--help"])
    run(wd, [command, "rules", "COR001"])
    json.loads(run(wd, [command, "schema"]))
    run(wd, [command, ROOT / "examples", "--bundle", "review"])
    report = json.loads((wd / "review" / "report.json").read_text())
    if len(list((wd / "review").iterdir())) != 5 or report["summary"]["units"] < 1:
        raise ValueError("Incomplete review bundle")
    if "connect-src 'none'" not in (wd / "review" / "report.html").read_text():
        raise ValueError("HTML did not include the offline policy")
    run(wd, [command, "-", "--fail-on", "error"], expected=1, stdin="def missing : Nat := sorry")
    run(wd, [command, "missing.lean"], expected=2)
    print("Verified all five reports and CLI exits 0, 1 and 2 from a fresh installation.")


def compiler(wd: Path, command: Path) -> None:
    text = "theorem t : True := sorry\ndef wrong : Nat := true"
    result = run(
        wd,
        [command, "-", "--trusted-lean", "-f", "json", "--fail-on", "error"],
        stdin=text,
        expected=1,
    )
    errors = [d["rule"] for d in json.loads(result)["findings"] if d["severity"] == "error"]
    if errors != ["COR006"]:
        raise ValueError("Trusted diagnostics were not projected correctly")
    (wd / "lakefile.toml").write_text('name = "assessment"\n\n[[lean_lib]]\nname = "Delivery"\n')
    package = wd / "Delivery"
    package.mkdir()
    (package / "Core.lean").write_text("namespace Delivery\ndef count : Nat := 42\nend Delivery\n")
    (wd / "Delivery.lean").write_text("import Delivery.Core\ndef answer : Nat := Delivery.count\n")
    run(wd, ["lake", "build", "Delivery"])
    data = run(wd, [command, "Delivery.lean", "--trusted-lake", "--fail-on", "error", "-f", "json"])
    report = json.loads(data)
    if report["mode"] != "trusted" or report["files"][0]["compiler"]["classified_units"] != 1:
        raise ValueError("Lake did not classify the cross-module data definition")
    print("Verified Lean diagnostics and a real two-module Lake build.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--compiler", action="store_true", help="Also test Lean and Lake on the built-in fixture"
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as path:
        wd = Path(path).resolve()
        command = install(wd)
        exercise(wd, command)
        if args.compiler:
            compiler(wd, command)
    print("Clean-room smoke passed.")


if __name__ == "__main__":
    main()

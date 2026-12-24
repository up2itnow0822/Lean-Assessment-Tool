"""Shared runner for exercising an installed release from an empty directory."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path


def expect(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def run(wd: Path, *args: str, stdin: str | None = None, expected: int = 0) -> str:
    executable = shutil.which("lean-assess")
    if not executable:
        raise ValueError("Install the current wheel first")
    result = subprocess.run(
        [executable, *args],
        input=stdin,
        text=True,
        capture_output=True,
        cwd=wd,
        timeout=120,
        check=False,
    )
    expect(
        result.returncode == expected, f"Unexpected exit {result.returncode}. {result.stderr[:280]}"
    )
    return result.stdout

"""Validate relative labels before using them as portable source ZIP members."""

import re
import unicodedata
from collections.abc import Iterable

from .inputs import SKIP

_DEVICE = re.compile(r"^(?:CON|CONIN\$|CONOUT\$|PRN|AUX|NUL|COM[0-9]|LPT[0-9]) *(?:[.]|$)")
_SKIPPED = {name.upper() for name in SKIP}


def _component(name: str) -> str:
    # Fold before testing separators, dot segments and device aliases (including LPT²).
    key = unicodedata.normalize("NFKC", name).lower().upper()
    if (
        not key
        or key.startswith((".", " ", "-"))
        or key.endswith((".", " "))
        or _DEVICE.match(key)
        or any(c in '/\\:*?"<>|' for c in key)
        or any(unicodedata.category(c) in {"Cc", "Cf", "Cs", "Zl", "Zp"} for c in key)
        or len(name.encode("utf-8")) > 255
    ):
        raise ValueError("Use portable path components without hidden, reserved or invalid names")
    return key


def check_labels(names: Iterable[str], *, project: bool) -> None:
    """A path can name a single file or one consistently spelled folder, never both."""
    seen: dict[tuple[str, ...], str | None] = {}
    for name in names:
        parts = name.split("/")
        if not project and len(parts) != 1:
            raise ValueError("Choose a project folder to preserve nested paths in a ZIP")
        prefix = ()
        for i, part in enumerate(parts):
            key = _component(part)
            directory = i < len(parts) - 1
            if directory and key in _SKIPPED:
                raise ValueError("Generated and dependency directories cannot be saved")
            prefix = (*prefix, key)
            if prefix in seen and (not directory or seen[prefix] != part):
                raise ValueError(
                    "Use distinct file and folder names, including on case-insensitive disks"
                )
            seen[prefix] = part if directory else None

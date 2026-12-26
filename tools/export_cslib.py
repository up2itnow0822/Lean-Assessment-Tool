"""Derive an offline public interface from pinned library text.

Run from the repository root with python3 -m tools.export_cslib SOURCE.
The input is the extracted cslib-4.38.0-rc2 release directory. The output
contains no implementations, theorem statements, comments or examples.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

from lean_assess.catalog import Catalog
from lean_assess.model import Source
from lean_assess.names import Declaration, Parameter
from lean_assess.proofs import project
from lean_assess.prop_types import PropNames


def inputs(root: Path) -> tuple[dict[str, str], str]:
    files = [root / "Cslib.lean", *sorted((root / "Cslib").rglob("*.lean"))]
    texts = {}
    manifest = hashlib.sha256()
    for path in files:
        if not path.is_file() or path.is_symlink():
            raise ValueError("Expected a regular Lean file")
        name = path.relative_to(root).as_posix()
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        manifest.update(f"{digest}  {name}\n".encode())
        texts[name] = data.decode("utf-8-sig")
    return texts, manifest.hexdigest()


def _input(p: Parameter) -> list:
    row = [p.name, p.proof, p.implicit, p.receiver, p.generalized, p.defaulted, p.depends_on]
    if p.domain.retained or p.initializer.names:
        row.extend((p.domain.retained, p.initializer.names, p.initializer.retained))
    return row


def _program_inputs(value: Declaration) -> list:
    """Keep argument order for proof positions and unambiguous method chains."""
    known = value.receiver_type.startswith("_root_.")
    program = known and not (value.predicate or value.data_family or value.witness)
    if program or any(p.proof for p in value.inputs):
        return [_input(p) for p in value.inputs]
    return []


def _pair(value: Declaration) -> list[str]:
    """Only carry concrete component types, never the result of an unapplied function."""
    if value.receiver_type != "_root_.Prod" or len(value.components) != 2:
        return []
    fields = []
    for field in value.components:
        if not field.receiver_type.startswith("_root_.") or field.predicate or field.witness:
            return []
        if field.arity and field.arity.total:
            return []
        fields.append(field.receiver_type)
    return fields


def signature(name: str, value: Declaration) -> tuple:
    # The compact interface stores a single layout. Inherited fields are
    # safe to consume by name without storing positional parent metadata.
    shape = (value.shape.named or value.shape) if value.shape else None
    return (
        name,
        int(value.predicate),
        int(value.protected),
        value.receiver_type,
        [value.arity.required, value.arity.total] if value.arity else None,
        int(value.data_family),
        int(value.witness),
        value.alias_of,
        value.element_type,
        [shape.fields, shape.implicits, shape.constructor] if shape else None,
        _pair(value),
        _program_inputs(value),
    )


def exports(texts: dict[str, str]) -> dict:
    catalog = Catalog(texts, (), release=True)
    modules = {}
    for group in catalog.groups():
        if len(group) != 1:
            raise ValueError("Expected acyclic library imports")
        path = next(iter(group))
        props = PropNames(index=catalog.index)
        project(Source(path, texts[path]), props=props)
        catalog.publish(path, props.names, group)
        module = path.removesuffix(".lean")
        deps = sorted({e.target for e in catalog.headers[path].imports if e.public})
        public = [
            signature(name, value)
            for name, value in sorted(props.names.public.items())
            if name not in props.names.ambiguous
        ]
        operators = [(ns, f.pattern, f.operator, sorted(f.joints)) for ns, f in props.names.syntax]
        digest = hashlib.sha256(texts[path].encode("utf-8")).hexdigest()
        modules[module] = [deps, public, operators, digest]
    return modules


def generate(root: Path) -> str:
    texts, digest = inputs(root)
    if digest != "18c16360c5d900202c8faae839a698e3d04df711cc0e4d2b09fa4901654b9256":
        raise ValueError("Expected the pinned CSLib library sources")
    modules = exports(texts)
    header = ["cslib-4.38.0-rc2", digest, len(modules)]

    def line(row: list) -> str:
        return json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n"

    return line(header) + "".join(line([key, *modules[key]]) for key in sorted(modules))


if __name__ == "__main__":
    sys.stdout.buffer.write(generate(Path(sys.argv[1])).encode("utf-8"))

"""Use the installed Init signatures for anonymous data constructors."""

from dataclasses import replace

from .names import Exports, Shape


def _shape(declarations: Exports, name: str, nested: str = "") -> Shape:
    """The constructors selected below have an implicit prefix and explicit fields."""
    inputs = declarations[name].inputs
    implicit = tuple(p.name for p in inputs if p.implicit)
    fields = []
    for p in inputs[len(implicit) :]:
        if p.implicit or p.proof is None:
            raise ValueError(f"Incomplete constructor signature for {name}")
        fields.append((p.name, p.proof))
    if not fields or (nested and len(fields) != 1):
        raise ValueError(f"Inconsistent fields for {name}")
    owners = ("_root_." + nested,) if nested else ()
    return Shape(tuple(fields), implicit, name.rpartition(".")[2], owners)


def builtins(declarations: Exports) -> dict[str, Shape]:
    # Nested wrappers have just one explicit field. For example, a UInt16 wraps
    # a BitVec, whose representation is a Fin with a number and a proof.
    shapes = {
        "Char": _shape(declarations, "Char.mk"),
        "Fin": _shape(declarations, "Fin.mk"),
        "String": _shape(declarations, "String.ofByteArray"),
        "Subtype": _shape(declarations, "Subtype.mk"),
        "Setoid": _shape(declarations, "Setoid.mk"),
        "Vector": _shape(declarations, "Vector.mk"),
        "BitVec": _shape(declarations, "BitVec.ofFin", "Fin"),
        "Rat": _shape(declarations, "Rat.mk'"),
    }
    for _unsigned in ("UInt8", "UInt16", "UInt32", "UInt64", "USize"):
        _signed = "I" + _unsigned[1:] if _unsigned == "USize" else _unsigned[1:]
        shapes[_unsigned] = _shape(declarations, _unsigned + ".ofBitVec", "BitVec")
        shapes[_signed] = _shape(declarations, _signed + ".of" + _unsigned, _unsigned)
    return shapes


def attach_layouts(declarations: Exports, layouts: dict[str, str]) -> dict[str, Shape]:
    """Obtain the field roles from the constructors before assigning them to callers."""
    shapes = builtins(declarations)
    for name, layout in layouts.items():
        decl = declarations[name]
        slots = tuple(
            replace(slot, shape=shapes[owner]) if owner != "-" else slot
            for slot, owner in zip(decl.inputs, layout.split(","), strict=True)
        )
        declarations[name] = replace(decl, inputs=slots)
    return shapes

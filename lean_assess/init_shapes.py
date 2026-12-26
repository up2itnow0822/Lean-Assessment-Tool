"""Use the installed Init signatures for anonymous data constructors."""

from .library import LIBRARY
from .names import Shape


def _shape(name: str, nested: str = "") -> Shape:
    """The constructors selected below have an implicit prefix and explicit fields."""
    inputs = LIBRARY.declarations[name].inputs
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


# Nested wrappers have just one explicit field. For example, a UInt16 wraps
# a BitVec, whose representation is a Fin with a number and a proof.
BUILTINS = {
    "Char": _shape("Char.mk"),
    "Fin": _shape("Fin.mk"),
    "String": _shape("String.ofByteArray"),
    "Subtype": _shape("Subtype.mk"),
    "Setoid": _shape("Setoid.mk"),
    "Vector": _shape("Vector.mk"),
    "BitVec": _shape("BitVec.ofFin", "Fin"),
    "Rat": _shape("Rat.mk'"),
}
for _unsigned in ("UInt8", "UInt16", "UInt32", "UInt64", "USize"):
    _signed = "I" + _unsigned[1:] if _unsigned == "USize" else _unsigned[1:]
    BUILTINS[_unsigned] = _shape(_unsigned + ".ofBitVec", "BitVec")
    BUILTINS[_signed] = _shape(_signed + ".of" + _unsigned, _unsigned)

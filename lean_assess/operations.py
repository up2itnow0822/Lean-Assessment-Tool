"""Reviewed constants, syntax and conventional spellings have distinct evidence."""

from .library import LIBRARY

# A reference is a review boundary. It need not be applied or executed.
CONSTANTS = {
    "unsafeCast": "SEC002",
    "unsafeIO": "SEC002",
    "unsafeBaseIO": "SEC002",
    "unsafeEIO": "SEC002",
    "IO.Process.spawn": "SEC004",
    "IO.Process.output": "SEC004",
    "IO.Process.run": "SEC004",
    "IO.Process.exit": "COR002",
    "IO.FS.removeFile": "SEC007",
    "IO.FS.removeDir": "SEC007",
    "IO.FS.removeDirAll": "SEC007",
    "Lean.loadPlugin": "SEC008",
    "Lean.loadDynlib": "SEC008",
    "sorryAx": "COR001",
    "panic": "COR002",
    "dbgTrace": "CLR007",
    "dbgTraceIfShared": "CLR007",
}
# Retain exact source checks for other versions. An open namespace
# alone cannot establish that one of these names exists.
COMPATIBILITY = {
    "IO.ofExceptUnsafe": "SEC002",
    "IO.Process.Child.spawn": "SEC004",
    "IO.Process.exec": "SEC004",
    "loadDynlib": "SEC008",
}
SYNTAX = {
    "sorry": "COR001",
    "admit": "COR001",
    "panic!": "COR002",
    "unreachable!": "COR002",
    "dbg_trace": "CLR007",
}
PARTIAL = {"get!", "head!", "tail!", "back!", "pop!", "min!", "max!", "find!", "getElem!"}
ACCESSORS = {name for name, decl in LIBRARY.declarations.items() if decl.operation}
DIRECT = CONSTANTS | dict.fromkeys(ACCESSORS, "COR003")
OPERATIONS = DIRECT | COMPATIBILITY | dict.fromkeys(PARTIAL, "COR003")
# The compiler also identifies values needed to interpret a whole expression.
# Naming one of these values alone is never a finding.
SIMPLIFICATIONS = {"id", "Bool.true", "Bool.false"}
IDENTITIES = DIRECT.keys() | SIMPLIFICATIONS
LEAVES = {name.rpartition(".")[2] for name in OPERATIONS.keys() | SIMPLIFICATIONS}

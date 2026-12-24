/-
List the indexed term parsers in the pinned Std grammar. Only the
toolchain's own search path is used. Do not load an assessed project.
-/
import Lean

open Lean

private def keys (table : Parser.TokenMap (Parser.Parser × Nat)) : Array String := Id.run do
  let mut result := #[]
  for (tk, _) in table do
    result := result.push (tk.toString false)
  return result.qsort (· < ·)

unsafe def main : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules (loadExts := true) #[{module := `Std}] {}
  let some category := Parser.getParserCategory? env `term
    | throw (IO.userError "Missing term category")
  let tables := category.tables
  IO.println (toJson (keys tables.leadingTable, keys tables.trailingTable)).compress

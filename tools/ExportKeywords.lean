/-
Refresh the bare keyword list from the pinned toolchain. No local project is loaded.
A qualified identifier may still use a component spelled like a reserved word.
-/
import Lean

open Lean

/-- Select only tokens which would otherwise look like identifiers to a source scanner. -/
def wordToken (word : String) : Bool :=
  match word.toList with
  | [] => false
  | first :: tail => isIdFirst first && tail.all isIdRest

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← importModules #[{module := `Std}] {}
  let words := (Parser.getTokenTable env).values.filter wordToken
  for name in words.qsort (· < ·) do
    IO.println name

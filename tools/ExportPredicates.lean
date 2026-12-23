/-
Refresh the public predicate-name index from the pinned toolchain only.
No project source or local packages are loaded. Output contains names, never definitions.
-/
import Lean

open Lean

/-- A predicate has result sort Prop, possibly behind parameters. -/
def predicateName? (name : Name) (decl : ConstantInfo) : Option String := do
  guard (!name.isInternal && !name.isAnonymous)
  guard decl.type.getForallBody.isProp
  let label := name.toString
  guard (!label.contains '«' && !label.startsWith "_private.")
  return label

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← importModules #[{module := `Std}] {}
  let names := env.constants.fold (fun (acc : Array String) n ci =>
    match predicateName? n ci with
    | none => acc
    | some label => acc.push label) #[]
  for name in names.qsort (· < ·) do
    IO.println name

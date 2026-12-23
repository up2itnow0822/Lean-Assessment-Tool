/-
Developer comparison for the pinned Lean distribution. This reads declaration
positions and kernel types from Init, Std and Lean, without loading a user project.
-/
import Lean
open Lean

structure Entry where
  origin : String
  name : String
  proof : Bool
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  deriving ToJson

/-- Predicate definitions are code. The sort of an inductive determines
whether its constructors carry evidence or data. -/
def classified? (info : ConstantInfo) : MetaM (Option Bool) := do
  match info with
  | .inductInfo _ => return some info.type.getForallBody.isProp
  | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ =>
    return some (← Meta.isProp info.type)
  | _ => return none

def inventory : MetaM Unit := do
  let env ← getEnv
  for (name, info) in env.constants do
    let label := privateToUserName name
    if label.isInternal || label.isAnonymous then continue
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx.toNat]!
    let some ranges ← findDeclarationRanges? name | continue
    let sel := ranges.selectionRange
    if sel.pos == sel.endPos then continue
    let some proof ← classified? info | continue
    let record : Entry := ⟨origin.toString, label.toString, proof,
      sel.pos.line, sel.pos.column, sel.endPos.line, sel.endPos.column⟩
    IO.println (toJson record).compress

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Lean}, {module := `Std}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' inventory)
    { fileName := "inventory", fileMap := default, maxHeartbeats := 0 } { env := env }

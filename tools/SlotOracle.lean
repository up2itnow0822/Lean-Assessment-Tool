/- Inventory typed data and proof inputs in the trusted, installed Lean distribution. -/
import Lean
open Lean

structure Slot where
  name : String
  proof : Bool
  explicit : Bool
  typeParam : Bool
  deriving ToJson

structure Signature where
  origin : String
  name : String
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  arguments : Array Slot
  deriving ToJson

def collect : MetaM Unit := do
  let env ← getEnv
  for (name, info) in env.constants do
    let .defnInfo _ := info | continue
    let label := privateToUserName name
    if label.isInternal || label.isAnonymous || !info.type.isForall then continue
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx.toNat]!
    let some ranges ← findDeclarationRanges? name | continue
    let sel := ranges.selectionRange
    if sel.pos == sel.endPos || (← Meta.isProp info.type) then continue
    let args ← Meta.forallTelescope info.type fun xs _ => do
      xs.mapM fun x => do
        let slot ← x.fvarId!.getDecl
        return Slot.mk slot.userName.toString (← Meta.isProp slot.type) slot.binderInfo.isExplicit (slot.type.isSort && !slot.type.isProp)
    if args.any (·.explicit) then
      let row := Signature.mk origin.toString label.toString sel.pos.line sel.pos.column
        sel.endPos.line sel.endPos.column args
      IO.println (toJson row).compress

unsafe def main : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Lean}, {module := `Std}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' collect)
    { fileName := "typed-arguments", fileMap := default, maxHeartbeats := 0 } { env := env }

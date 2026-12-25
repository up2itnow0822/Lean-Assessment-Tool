/-
Derive the parameter order and implicit type inputs of Init functions.
Print metadata only. Run in a clean checkout with the pinned toolchain.
-/
import Lean

open Lean

private def readable (n : Name) : Bool :=
  !n.isAnonymous && !n.isInternalOrNum && !n.hasMacroScopes &&
    !n.toString.contains '«' && !(n.toString.toList.any Char.isWhitespace)

private def eligible (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo _ | .ctorInfo _ | .opaqueInfo _ | .inductInfo _ | .axiomInfo _ => true
  | _ => false

private def describe (name : Name) (args : Array Expr) (result : Expr) : MetaM (Option String) := do
  let mut params := #[]
  let mut types : Std.HashMap Expr String := {}
  let mut relevant := false
  for x in args do
    let slot ← x.fvarId!.getDecl
    let implicit := !slot.binderInfo.isExplicit
    let label := if readable slot.userName then slot.userName.toString else "_"
    if implicit && slot.type.isSort && label != "_" then
      types := types.insert x label
    let domain := slot.type.cleanupAnnotations
    let nested := domain.isApp && domain.getAppNumArgs == 1
    let variableName := types.getD (if nested then domain.appArg! else domain) ""
    if !implicit && !variableName.isEmpty then relevant := true
    params := params.push (Json.arr #[toJson label, toJson implicit, toJson variableName,
      toJson (nested && !variableName.isEmpty)])
  if !relevant then return none
  let output := result.cleanupAnnotations
  let slots := if output.isApp then output.getAppArgs else #[output]
  let matchesResult := slots.filterMap fun y => types[y]?
  return some (Json.arr #[toJson name.toString, toJson params, toJson matchesResult,
    toJson (types.getD output "")]).compress

private def collect : MetaM Unit := do
  let env ← getEnv
  let mut rows := #[]
  for (name, info) in env.constants do
    unless eligible info && info.type.isForall && readable name && !isPrivateName name &&
      !isAuxRecursor env name && !isNoConfusion env name do continue
    let some row ← Meta.forallTelescope info.type (describe name) | continue
    rows := rows.push row
    for alias in getRevAliases env name do
      if readable alias && getAliases env alias true == [name] && (env.find? alias).isNone then
        let some short ← Meta.forallTelescope info.type (describe alias) | continue
        rows := rows.push short
  for row in rows.qsort (· < ·) do IO.println row

unsafe def main : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' collect)
    { fileName := "Init type arguments", fileMap := default, maxHeartbeats := 0 } { env := env }

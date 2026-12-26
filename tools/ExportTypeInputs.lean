/-
Derive the parameter order and implicit type inputs of Init functions.
Print metadata only. Run in a clean checkout with the pinned toolchain.
The layouts mode records shared type variables in the input and output
types of collection operations. A number is the position of a type
parameter, an array represents a type constructor and null means unknown.
Only the result of a function is needed when checking a lambda body.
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

private def owners := [`List, `Array, `Vector, `Option, `Prod]

private def pattern (vars : Std.HashMap Expr Nat) (type : Expr) : Nat → Json
  | 0 => Json.null
  | fuel + 1 => Id.run do
    let t := type.cleanupAnnotations
    if let some i := vars[t]? then return toJson i
    if let .forallE _ _ ret _ := t then
      let child := pattern vars ret fuel
      if child == Json.null then return Json.null
      return Json.arr #[toJson "fun", child]
    let some name := t.getAppFn.constName? | return Json.null
    unless owners.contains name do return Json.null
    let size := if name == `Prod then 2 else 1
    let parts := t.getAppArgs.extract 0 size
    let items := parts.map (fun arg => pattern vars arg fuel)
    if items.size != size || items.all (· == Json.null) then return Json.null
    return Json.arr (#[toJson name.toString] ++ items)

private def layouts (name : Name) (args : Array Expr) (result : Expr) : MetaM (Option String) := do
  let mut params := #[]
  let mut types : Std.HashMap Expr Nat := {}
  let mut relevant := false
  for x in args do
    let slot ← x.fvarId!.getDecl
    let implicit := !slot.binderInfo.isExplicit
    let label := if readable slot.userName then slot.userName.toString else "_"
    if slot.type.isSort then types := types.insert x params.size
    let part := pattern types slot.type 8
    if !implicit && part != Json.null then relevant := true
    params := params.push (Json.arr #[toJson label, toJson implicit, toJson (slot.type.isOptParam || slot.type.isAutoParam), part])
  let output := pattern types result 8
  if !relevant || output == Json.null then return none
  return some (Json.arr #[toJson name.toString, output, toJson params]).compress

private def collect (project : Bool) : MetaM Unit := do
  let env ← getEnv
  let mut rows := #[]
  for (name, info) in env.constants do
    unless eligible info && info.type.isForall && readable name && !isPrivateName name &&
      !isAuxRecursor env name && !isNoConfusion env name do continue
    if project && name != `id && !owners.contains name.getPrefix then continue
    let details := if project then layouts else describe
    let some row ← Meta.forallTelescope info.type (details name) | continue
    rows := rows.push row
    for alias in getRevAliases env name do
      if readable alias && getAliases env alias true == [name] && (env.find? alias).isNone then
        let some short ← Meta.forallTelescope info.type (details alias) | continue
        rows := rows.push short
  for row in rows.qsort (· < ·) do IO.println row

unsafe def main (args : List String) : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' (collect (args == ["layouts"])))
    { fileName := "Init type arguments", fileMap := default, maxHeartbeats := 0 } { env := env }

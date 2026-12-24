/-
Derive public Init definition and constructor roles from the pinned toolchain.
Regenerate only in a clean toolchain directory, without a project LEAN_PATH.
The second column is visibility. P marks a proof, R the first parameter
with the enclosing namespace's type, and D an ordinary value. Lowercase
marks inferred arguments which @ makes positional. An underscore means
Lean did not give the parameter a usable source name. A row with an arrow
is a unary method whose result type has methods requiring proofs. A method
that takes implicit evidence can have both a signature and a projection row.
-/
import Lean
open Lean

private def readable (n : Name) : Bool :=
  !n.isAnonymous && !n.isInternalOrNum && !n.hasMacroScopes &&
    !(n.toString.toList.any Char.isWhitespace)

private structure Signature where
  roles : String
  labels : Array String
  result : Option Name

private def describe (name : Name) (args : Array Expr) (result : Expr) : MetaM Signature := do
  let mut slots := ""
  let mut names := #[]
  for x in args do
    let slot ← x.fvarId!.getDecl
    let role ← if ← Meta.isProp slot.type then pure 'P'
      else if !slots.contains 'R' && slot.binderInfo.isExplicit &&
          slot.type.cleanupAnnotations.getAppFn.constName? == some name.getPrefix then pure 'R'
      else pure 'D'
    slots := slots.push (if slot.binderInfo.isExplicit then role else role.toLower)
    names := names.push (if readable slot.userName then slot.userName.toString else "_")
  return ⟨slots, names, result.cleanupAnnotations.getAppFn.constName?⟩

private def collect : MetaM Unit := do
  let env ← getEnv
  let mut rows := #[]
  let mut owners : Std.HashSet Name := {}
  let mut projections := #[]
  for (name, info) in env.constants do
    match info with
    | .defnInfo _ | .ctorInfo _ => pure ()
    | _ => continue
    if !readable name || isPrivateName name || isAuxRecursor env name || isNoConfusion env name then
      continue
    if !info.type.isForall || (← Meta.isProp info.type) then continue
    let some range ← findDeclarationRanges? name | continue
    let pos := range.selectionRange
    let .str _ last := name | continue
    if pos.pos.line != pos.endPos.line || pos.pos.column + last.length > pos.endPos.column then
      continue
    let sig ← Meta.forallTelescope info.type (describe name)
    let visibility := if isProtected env name then "protected" else "open"
    if sig.roles.contains 'P' || sig.roles.contains 'p' then
      let labels := String.intercalate " " sig.labels.toList
      rows := rows.push s!"{name} {visibility} {sig.roles} {labels}"
      if sig.roles.contains 'R' then owners := owners.insert name.getPrefix
    if sig.roles.contains 'R' && !sig.roles.contains 'D' && !sig.roles.contains 'P' then
      if let some target := sig.result then
        projections := projections.push (target, s!"{name} {visibility} -> {target}")
  for (target, row) in projections do
    if owners.contains target then rows := rows.push row
  for row in rows.qsort (· < ·) do IO.println row

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' collect)
    { fileName := "Init arguments", fileMap := default, maxHeartbeats := 0 } { env := env }

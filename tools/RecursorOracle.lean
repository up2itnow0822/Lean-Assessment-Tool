/-
Record the public recursors of Init with a single motive and data scrutinee.
Each row gives the parameter order and the number of binders in a branch
before the motive is returned. A nonbranch argument is either the motive
or a known data input. Do not assume Sort-polymorphic domains are data.
-/
import Lean

open Lean

private def readable (name : Name) : Bool :=
  !name.isAnonymous && !name.isInternalOrNum && !name.hasMacroScopes &&
    !name.toString.contains '«' && !(name.toString.toList.any Char.isWhitespace)

private def describe (name : Name) (args : Array Expr) (result : Expr) : MetaM (Option String) := do
  let motive := result.getAppFn
  unless motive.isFVar && result.isApp do return none
  let major := result.appArg!
  unless major.isFVar && (← Meta.inferType major).getAppFn.isConstOf name.getPrefix do
    return none
  let mut entries := #[]
  for x in args do
    let slot ← x.fvarId!.getDecl
    let label := if readable slot.userName then slot.userName.toString else "_"
    let domain := slot.type.cleanupAnnotations
    let kind ← if x == motive then pure "motive"
      else if domain.getForallBody.getAppFn == motive then
        pure s!"{domain.getForallArity}"
      else if (← Meta.getLevel domain).isNeverZero then pure "data"
      else return none
    entries := entries.push (Json.arr #[toJson label, toJson (!slot.binderInfo.isExplicit), toJson kind])
  return some (Json.arr #[toJson name.toString, Json.arr entries]).compress

private def collect : MetaM Unit := do
  let env ← getEnv
  let mut rows := #[]
  for (name, info) in env.constants do
    let .str owner last := name | continue
    unless ["rec", "casesOn", "recOn"].contains last && readable name &&
      !isPrivateName name && !owner.isAnonymous do continue
    let some (.inductInfo family) := env.find? owner | continue
    unless family.all.length == 1 && !family.isNested do continue
    unless (info matches .recInfo _) || isAuxRecursor env name do continue
    if let some row ← Meta.forallTelescope info.type (describe name) then
      rows := rows.push row
  for row in rows.qsort (· < ·) do IO.println row

unsafe def main : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' collect)
    { fileName := "Init recursors", fileMap := default, maxHeartbeats := 0 } { env := env }

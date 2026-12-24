/-
Do not treat a library name like "some" or "String.Slice" as an
automatically introduced parameter. Only output names from the pinned
toolchain. A namespaced type must still be referenced in the right scope.
-/
import Lean
open Lean

private def addRoot (acc : Std.HashSet String) (n : Name) : Std.HashSet String :=
  match n with
  | .str .anonymous label =>
    if !n.isInternal && n.toString == label && !label.startsWith "_" then acc.insert label else acc
  | _ => acc

private def addType (names : Std.HashSet String) (n : Name) (info : ConstantInfo) :
    Std.HashSet String := Id.run do
  let .str parent label := n | return names
  if parent.isAnonymous || !label.toList.head?.any Char.isUpper then return names
  if n.isInternalOrNum || n.hasMacroScopes || isPrivateName n then return names
  if !info.type.getForallBody.isSort || n.toString.contains '«' then return names
  return names.insert n.toString

unsafe def main : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let decls := env.constants.fold (fun acc n _ => addRoot acc n) {}
  let roots := (getAliasState env).fold (fun acc n _ => addRoot acc n) decls
  let libs ← importModules #[{module := `Lean}, {module := `Std}] {}
  let names := libs.constants.fold addType roots
  for name in names.toArray.qsort (· < ·) do IO.println name

/-
Derive public Init and Std definition and constructor roles from the pinned toolchain.
Regenerate only in a clean toolchain directory, without a project LEAN_PATH.
Module rows list public imports in dependency order. The first three columns
of a signature are module, declaration and visibility. Include calls with
proof arguments, Init functions over scalars, and Init functions taking a
value of their generic result type, such as a fallback or accumulator.
The latter require the result to live in Type for all instantiations.
Include collection functions where a lookup can return a callable or
a callback can receive one of the collection's elements.
P marks a proof, R the first parameter with the enclosing namespace's type,
and D an ordinary value. An elements row identifies a method whose
result has exactly the receiver's element type, even when the collection
type changes. Lowercase
marks inferred arguments which @ makes positional. An optional bit mask after
/ records defaulted arguments in the same order. When present, the comma-separated
suffix after @ lists direct constructor types for those positions. A dash means
no layout was recorded. A final = marks a method
that returns the same type constructor as its receiver. An underscore means
Lean did not give the parameter a usable source name. A row with an arrow
is a unary method whose result type has methods requiring proofs. A method
that takes implicit evidence can have both a signature and a projection row.
An access row identifies a conventional partial accessor by its full name.
A names row records simple public names sharing a module, namespace and
visibility. It distinguishes a closer imported name from one supplied by
a local open. It records no implementations or theorem statements.
-/
import Lean
open Lean

private def readable (n : Name) : Bool :=
  !n.isAnonymous && !n.isInternalOrNum && !n.hasMacroScopes &&
    !(n.toString.toList.any Char.isWhitespace)

private def accessors : List String :=
  ["get!", "head!", "tail!", "back!", "pop!", "min!", "max!", "find!", "getElem!"]

private structure Signature where
  roles : String
  layouts : Array String
  labels : Array String
  result : Option Name
  knownInputs : Bool
  elements : Option Name

private def scalarTypes : List Name :=
  [`Nat, `Int, `Fin, `BitVec, `Bool, `Char, `String, `Float, `Float32,
    `UInt8, `UInt16, `UInt32, `UInt64, `USize, `Int8, `Int16, `Int32, `Int64, `ISize]

-- Only records with fixed proof positions, including the integer wrappers.
-- Subtype needs the role of its carrier, so the head alone cannot determine it.
private def layout (type : Expr) : String := Id.run do
  let some name := type.cleanupAnnotations.getAppFn.constName? | return "-"
  if [`Fin, `Char, `Rat, `String, `Vector, `BitVec, `UInt8, `UInt16, `UInt32, `UInt64, `USize,
      `Int8, `Int16, `Int32, `Int64, `ISize].contains name then return name.toString
  return "-"

private def collectionCall (name : Name) : Bool :=
  [`List.get, `Vector.get, `Array.get].contains name ||
    ([`List, `Array, `Option, `Vector].contains name.getPrefix &&
    ["map", "filter", "filterMap", "flatMap", "bind", "foldl", "foldr", "all", "any"].contains
      name.getString!)

private def element? (type : Expr) : Option Expr := do
  let type := type.cleanupAnnotations
  let some owner := type.getAppFn.constName? | none
  guard ([`List, `Array, `Option, `Vector, `Subarray].contains owner)
  let item ← type.getAppArgs[0]?
  guard item.isFVar
  return item

private def describe (name : Name) (args : Array Expr) (result : Expr) : MetaM Signature := do
  let mut scalarInputs := true
  let mut returnsInput := false
  let mut dataResult := result.isFVar
  let mut slots := ""
  let mut defaults := ""
  let mut layouts := #[]
  let mut names := #[]
  let mut elements := none
  for x in args do
    let slot ← x.fvarId!.getDecl
    layouts := layouts.push (layout slot.type)
    unless slot.type.cleanupAnnotations.getAppFn.constName?.any scalarTypes.contains do
      scalarInputs := false
    if dataResult && slot.type.cleanupAnnotations == result then
      returnsInput := true
    -- The universe of a Sort-polymorphic parameter may be zero. For
    -- instance, the input of id can be evidence. Do not assume data.
    if dataResult then
      dataResult := (← Meta.getLevel slot.type).isNeverZero
    let role ← if ← Meta.isProp slot.type then pure 'P'
      else if !slots.contains 'R' && slot.binderInfo.isExplicit &&
          slot.type.cleanupAnnotations.getAppFn.constName? == some name.getPrefix then pure 'R'
      else pure 'D'
    if role == 'R' then
      if let some element := element? slot.type then
        if element? result == some element then
          elements := result.cleanupAnnotations.getAppFn.constName?
    slots := slots.push (if slot.binderInfo.isExplicit then role else role.toLower)
    defaults := defaults.push (if slot.type.isOptParam || slot.type.isAutoParam then '1' else '0')
    names := names.push (if readable slot.userName then slot.userName.toString else "_")
  if defaults.contains '1' then slots := slots ++ "/" ++ defaults
  return ⟨slots, layouts, names, result.cleanupAnnotations.getAppFn.constName?,
    scalarInputs || (returnsInput && dataResult), elements⟩

private def publicName (n : Name) (info : ConstantInfo) : Bool := Id.run do
  if !readable n || isPrivateName n || n.toString.contains '«' then return false
  match info with
  | .defnInfo _ | .ctorInfo _ | .opaqueInfo _ | .inductInfo _ | .axiomInfo _ => return true
  | _ => return false

private def writtenName (env : Environment) (n : Name) (last : String)
    (info : ConstantInfo) : MetaM Bool := do
  unless publicName n info && !isAuxRecursor env n && !isNoConfusion env n do return false
  if last.toList.head?.any Char.isUpper && info.type.getForallBody.isSort then return true
  let some range ← findDeclarationRanges? n | return false
  let pos := range.selectionRange
  return pos.pos.line == pos.endPos.line && pos.pos.column + last.length <= pos.endPos.column

private def collect : MetaM Unit := do
  let env ← getEnv
  let mut rows := #[]
  let mut catalog : Std.HashMap String (Array String) := {}
  let mut owners : Std.HashSet Name := {}
  let mut projections := #[]
  let mut modules : Std.HashSet Name := {}
  for (name, info) in env.constants do
    let .str _ last := name | continue
    if ← writtenName env name last info then
      let some idx := env.getModuleIdxFor? name | continue
      let origin := env.header.moduleNames[idx]!
      let provider := if (`Init).isPrefixOf origin then `Init else origin
      let visibility := if isProtected env name then "protected" else "open"
      let ns := if name.getPrefix.isAnonymous then "_root_" else name.getPrefix.toString
      let key := s!"{provider} {ns} {visibility} names"
      catalog := catalog.insert key ((catalog.getD key #[]).push last)
      modules := modules.insert provider
    if accessors.contains last && readable name && !isPrivateName name then
      let some idx := env.getModuleIdxFor? name | continue
      let origin := env.header.moduleNames[idx]!
      let provider := if (`Init).isPrefixOf origin then `Init else origin
      let visibility := if isProtected env name then "protected" else "open"
      rows := rows.push s!"{provider} {name} {visibility} access"
      modules := modules.insert provider
    match info with
    | .defnInfo _ | .ctorInfo _ => pure ()
    | _ => continue
    if !readable name || isPrivateName name || isAuxRecursor env name || isNoConfusion env name then
      continue
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx]!
    unless (`Init).isPrefixOf origin || (`Std).isPrefixOf origin do continue
    let provider := if (`Init).isPrefixOf origin then `Init else origin
    if !info.type.isForall || (← Meta.isProp info.type) then continue
    let some range ← findDeclarationRanges? name | continue
    let pos := range.selectionRange
    if pos.pos.line != pos.endPos.line || pos.pos.column + last.length > pos.endPos.column then
      continue
    let sig ← Meta.forallTelescope info.type (describe name)
    let visibility := if isProtected env name then "protected" else "open"
    let hasProof := sig.roles.contains 'P' || sig.roles.contains 'p'
    let unary := sig.roles.contains 'R' && !sig.roles.contains 'D' && !sig.roles.contains 'P'
    if let some target := sig.elements then
      if provider == `Init then
        rows := rows.push s!"{provider} {name} {visibility} elements {target}"
    if hasProof || (provider == `Init && (sig.knownInputs || collectionCall name ||
        (sig.elements.isSome && !unary))) then
      let labels := String.intercalate " " sig.labels.toList
      let same := sig.roles.contains 'R' && sig.result == some name.getPrefix
      let fields := if sig.layouts.all (· == "-") then ""
        else "@" ++ String.intercalate "," sig.layouts.toList
      let roles := sig.roles ++ fields ++ (if same then "=" else "")
      rows := rows.push s!"{provider} {name} {visibility} {roles} {labels}"
      modules := modules.insert provider
      if hasProof && sig.roles.contains 'R' then owners := owners.insert name.getPrefix
    if unary then
      if let some target := sig.result then
        projections := projections.push (target, provider, s!"{provider} {name} {visibility} -> {target}")
  for (target, provider, row) in projections do
    if owners.contains target then
      rows := rows.push row
      modules := modules.insert provider
  -- Init is the implicit default. Record just the portion of the public
  -- import graph that can supply one of the additional declarations.
  modules := modules.erase `Init
  for m in env.header.moduleNames, data in env.header.moduleData do
    let deps := data.imports.filterMap fun dep =>
      if dep.isExported && modules.contains dep.module then some dep.module.toString else none
    if modules.contains m || !deps.isEmpty then
      modules := modules.insert m
      IO.println (String.intercalate " " ("module" :: m.toString :: deps.toList))
  for (key, names) in catalog do
    let labels := String.intercalate " " (names.qsort (· < ·)).toList
    rows := rows.push s!"{key} {labels}"
  for row in rows.qsort (· < ·) do IO.println row

unsafe def main : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules #[{module := `Init}, {module := `Std}, {module := `Lean}] {} (loadExts := true)
  let _ ← Core.CoreM.toIO (Meta.MetaM.run' collect)
    { fileName := "Library arguments", fileMap := default, maxHeartbeats := 0 } { env := env }

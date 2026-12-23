/-
Trusted CLI mode only. Elaboration may execute arbitrary Lean programs.
Emit ranges in normalized UTF-8 bytes, the unit Lean uses for Syntax.
-/
import Lean

open Lean Lean.Elab

namespace LeanAssess

structure Span where
  kind : String
  start : Nat
  stop : Nat
  deriving ToJson

def spanOf (kind : String) (stx : Syntax) : Option Span := do
  let range ← stx.getRange? (canonicalOnly := true)
  guard (range.start < range.stop)
  return ⟨kind, range.start.byteIdx, range.stop.byteIdx⟩

/-- Header information is available even if the declaration body failed.
For an inferred return type prefer the final declaration type. -/
def declaration (ctx : ContextInfo) (env : Environment) (value : Dynamic) :
    IO (Option Span) := do
  let some d := value.get? Term.DeclValueInfo | return none
  let mut proof := d.isProof
  if let some decl := env.find? d.declName then
    proof ← { ctx with env }.runMetaM {} (Meta.isProp decl.type)
  return spanOf (if proof then "proof" else "program") d.headerRef

def tactic (ctx : ContextInfo) (ti : TacticInfo) : IO (Option Span) := do
  let k := ti.stx.getKind
  let wrapper := k == `Lean.Parser.Term.byTactic || k == `Lean.Parser.Term.byTactic'
  if !wrapper && (ti.stx.getRange? (canonicalOnly := true)).isNone then return none
  let some goal := ti.goalsBefore.head? | return none
  let proof ← { ctx with mctx := ti.mctxBefore }.runMetaM {} <| goal.withContext do
    Meta.isProp (← goal.getType)
  if proof then return spanOf "term" ti.stx
  if wrapper then return spanOf "dataTactic" ti.stx
  return none

def classify (ctx : ContextInfo) (env : Environment) (info : Info) :
    IO (Option Span) := do
  match info with
  | .ofCustomInfo ci => declaration ctx env ci.value
  | .ofTacticInfo ti => tactic ctx ti
  | .ofTermInfo ti =>
    if ti.isBinder then
      let .fvar id := ti.expr | return none
      let dataParam ← ti.runMetaM ctx do
        let decl ← id.getDecl
        return decl.binderInfo.isExplicit && !(← Meta.isProp decl.type)
      return if dataParam then spanOf "dataBinder" ti.stx else none
    let .original .. := ti.stx.getHeadInfo | return none
    let proof ← ti.runMetaM ctx do
      if let some expected := ti.expectedType? then
        let target ← instantiateMVars expected
        if !target.isMVar then return ← Meta.isProp target
      Meta.isProof ti.expr
    if proof then
      return spanOf "term" ti.stx
    return none
  | _ => return none

def inspect (s : Command.State) : IO (Array Span × Nat) := do
  let mut result := (#[], 0)
  for tree in s.infoState.trees do
    result ← tree.foldInfoM (init := result) fun ctx info (spans, missing) => do
      try
        if let some span ← classify ctx s.env info then
          return (spans.push span, missing)
        return (spans, missing)
      catch _ =>
        -- Recovery trees may contain unresolved metavariables. Report incomplete evidence.
        return (spans, missing + 1)
  return result

/-- Inspect the metavariables carried by a diagnostic before it becomes plain text.
An error can cover the outer data-producing `by` while only proofs are outstanding. -/
partial def goalMessages (d : MessageData) (context? : Option MessageDataContext := none) :
    Array (MessageDataContext × MVarId) :=
  match d with
  | .withContext ctx part => goalMessages part (some ctx)
  | .ofGoal id => match context? with
    | some ctx => #[(ctx, id)]
    | none => #[]
  | .compose a b => goalMessages a context? ++ goalMessages b context?
  | .tagged _ v | .withNamingContext _ v | .nest _ v | .ofWidget _ v
  | .ofOriginatingSyntax _ v | .group v => goalMessages v context?
  | _ => #[]

def dataGoal? (context : MessageDataContext) (id : MVarId) : IO (Option String) := do
  let info : ContextInfo := {
    env := context.env, mctx := context.mctx, options := context.opts
    fileMap := default, ngen := {}, parentDecl? := none }
  info.runMetaM context.lctx <| id.withContext do
    let type ← instantiateMVars (← id.getType)
    if ← Meta.isProp type then return none
    return some ("⊢ " ++ toString (← Meta.ppExpr type))

def diagnostic? (msg : Message) : IO (Option Json) := do
  if !msg.data.hasTag (· == `Tactic.unsolvedGoals) then
    return some (← msg.toJson)
  let goals := goalMessages msg.data
  if goals.isEmpty then return some (← msg.toJson)
  let mut targets := #[]
  for (context, id) in goals do
    if let some ty ← dataGoal? context id then targets := targets.push ty
  if targets.isEmpty then return none
  let detail := "Unsolved program goal.\n" ++ String.intercalate "\n" targets.toList
  return some ((← msg.toJson).setObjVal! "data" (toJson detail))

/-- Structures and inductive declarations have no DeclValueInfo body. Inspect the
kernel result sort at the source name, restricted to this module's declarations. -/
def inductives (env : Environment) (file : FileMap) : Array Span := Id.run do
  let mut spans := #[]
  for (name, info) in env.constants.map₂ do
    let .inductInfo _ := info | continue
    let some ranges := declRangeExt.find? env name | continue
    let head := ranges.selectionRange
    let first := (file.ofPosition head.pos).byteIdx
    let stop := (file.ofPosition head.endPos).byteIdx
    if first < stop then
      let kind := if info.type.getForallBody.isProp then "proof" else "program"
      spans := spans.push ⟨kind, first, stop⟩
  return spans

def analyze (input fileName moduleName : String) : IO Json := do
  let ctx := Parser.mkInputContext input fileName
  let (header, parser, log) ← Parser.parseHeader ctx
  let opts := ({} : Options).setBool `Elab.async false
  let (env, log) ← processHeader header opts log ctx (mainModule := moduleName.toName)
  let failed := log.hasErrors
  let mut spans := #[]
  let mut missing := 0
  let mut messages := log
  if !failed then
    let state ← IO.processCommands ctx parser (Command.mkState env log opts)
    messages := state.commandState.messages
    let (ranges, count) ← inspect state.commandState
    spans := ranges ++ inductives state.commandState.env ctx.fileMap
    missing := count
  let mut diagnostics := #[]
  for msg in messages.toList do
    if msg.severity != .information then
      try
        if let some diagnostic ← diagnostic? msg then diagnostics := diagnostics.push diagnostic
      catch _ =>
        missing := missing + 1
        diagnostics := diagnostics.push (← msg.toJson)
  return Json.mkObj [("lean", toJson Lean.versionString), ("headerFailed", toJson failed),
    ("spans", toJson spans), ("missing", toJson missing), ("messages", toJson diagnostics)]

end LeanAssess

/-- Read a single source from stdin and emit one framed record after any project output. -/
unsafe def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let [fileName, moduleName] := args | throw <| IO.userError "Expected file and module names"
  let source ← (← IO.getStdin).readToEnd
  let report ← LeanAssess.analyze source fileName moduleName
  IO.println ("\nLEAN_ASSESS_JSON " ++ report.compress)

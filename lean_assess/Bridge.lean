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
    if ti.isBinder then return none
    let .original .. := ti.stx.getHeadInfo | return none
    if ← ti.runMetaM ctx (Meta.isProof ti.expr) then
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
    spans := ranges
    missing := count
  let mut diagnostics := #[]
  for msg in messages.toList do
    if msg.severity != .information then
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

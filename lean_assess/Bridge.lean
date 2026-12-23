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

/-- BodyInfo can precede fixLevelParams for a lifted local recursive definition.
Use the levels that Lean assigned to those constants before querying their types. -/
private def restoreLevels (env : Environment) (v : Expr) : Expr :=
  v.replace fun e => do
    let .const name [] := e | none
    let some info := env.find? name | none
    guard (!info.levelParams.isEmpty)
    return mkConst name (info.levelParams.map mkLevelParam)

/-- Lean.Elab.Term.elabLetRec applies a lambda to one placeholder per
declaration. Match those arguments to their original identifiers even in
synthetic do or tactic wrappers. A continuation may also have open goals. -/
private def localHelpers (ctx : ContextInfo) (env : Environment) (ti : TermInfo) :
    IO (Array Span) :=
  ti.runMetaM { ctx with env } do
    let e := restoreLevels env (← instantiateMVars ti.expr)
    let args := e.consumeMData.getAppArgs
    let decls := ti.stx[1][0].getSepArgs
    unless args.size == decls.size do return #[]
    if ← Meta.isProof e then return #[]
    let mut spans := #[]
    for arg in args, decl in decls do
      let id := decl[2][0][0][0]
      unless id.isIdent do continue
      let some name := spanOf "" id | continue
      let some body := spanOf "" decl | continue
      -- A proof helper's equations are hidden together, including every
      -- pattern. Unresolved data helpers can prevent #guard evaluation.
      let kind := if ← Meta.isProof arg then "recursiveProof"
        else if arg.isMVar then "unresolvedRecursion" else "recursiveData"
      spans := spans.push ⟨kind, name.start, body.stop⟩
    return spans

def classify (ctx : ContextInfo) (env : Environment) (info : Info) :
    IO (Option Span) := do
  match info with
  | .ofCommandInfo ci =>
    -- Use the actual evaluator's command, including commands under a local
    -- option. A quotation or a command that merely mentions #guard is inert.
    if ci.elaborator == ``Lean.Elab.Tactic.GuardExpr.evalGuardCmd then
      return spanOf (if ci.stx.hasMissing then "incompleteGuard" else "guard") ci.stx
    return none
  | .ofCustomInfo ci => declaration ctx env ci.value
  | .ofTacticInfo ti => tactic ctx ti
  | .ofTermInfo ti =>
    let .original .. := ti.stx.getHeadInfo | return none
    let proof ← ti.runMetaM ctx do
      if let some expected := ti.expectedType? then
        let target ← instantiateMVars expected
        if !target.isMVar then return ← Meta.isProp target
      Meta.isProof ti.expr
    return if proof then spanOf "term" ti.stx else none
  | _ => return none

/-- Only data uses count. A local proof's type can also mention an input. -/
structure DataRefs where
  ids : Std.HashSet FVarId := {}
  incomplete : Bool := false
  placeholder : Bool := false

private abbrev Helpers := Std.HashMap Name DataRefs

structure Uses extends DataRefs where
  seen : Std.HashSet Expr := {}

private abbrev UsageM := StateRefT Uses MetaM

/-- A proof eliminator receives implicit parameters, indices and a motive.
These can mention data solely to type the proof. Keep the result type after
applying the motive, the computational branches and any further applications. -/
private def proofElimination? (e : Expr) : MetaM (Option (Array Expr)) := do
  unless e.isApp do return none
  let .const name _ := e.getAppFn | return none
  let env ← getEnv
  if let some m ← Meta.matchMatcherApp? e (alsoCasesOn := true) then
    unless ← m.discrs.anyM Meta.isProof do return none
    let discrs := if isCasesOnRecursor env name then #[] else m.discrs
    return some (#[(← Meta.inferType e).headBeta] ++ discrs ++ m.alts ++ m.remaining)
  if let some (.recInfo r) := env.find? name then
    let args := e.getAppArgs
    let some major := args[r.getMajorIdx]? | return none
    unless ← Meta.isProof major do return none
    let minors := args.extract r.getFirstMinorIdx r.getFirstIndexIdx
    return some (#[(← Meta.inferType e).headBeta] ++ minors ++ args.extract (r.getMajorIdx + 1))
  -- Lean's non-dependent equality recursors and recOn wrappers lower to
  -- primitive recursors with the arguments in a different order.
  if isRecOnRecursor env name || (isAuxRecursor env name && name.getPrefix == ``Eq) ||
      [``HEq.ndrec, ``HEq.ndrecOn, ``HEq.homo_ndrec, ``HEq.homo_ndrec_symm, ``HEq.elim].contains name then
    if let some value ← Meta.unfoldDefinition? e (ignoreTransparency := true) then
      return some #[value]
  return none

private partial def observe (e : Expr) (checkHoles : Bool) (helpers : Helpers := {}) :
    UsageM Unit := Meta.withIncRecDepth do
  if (← get).incomplete || (!checkHoles && !e.hasFVar) || (← get).seen.contains e then return
  (Core.checkSystem "LeanAssess.observe" : MetaM Unit)
  modify fun s => { s with seen := s.seen.insert e }
  if ← Meta.isProof e then return
  if e.isSorry || e.isMVar then
    modify fun s => { s with incomplete := true, placeholder := e.isNonSyntheticSorry }
    return
  -- let rec is lifted into a closure. Its compiler-generated arguments include
  -- proof-only captures. Use the helper's original body before closure conversion.
  unless helpers.isEmpty do
    if let .const name _ := e.getAppFn then
      if let some refs := helpers[name]? then
        modify fun s => { s with toDataRefs := { refs with ids := s.ids.union refs.ids } }
        return
  let walk := fun x => observe x checkHoles helpers
  if let some parts ← proofElimination? e then
    for part in parts do walk part
    return
  match e with
  | .fvar id => modify fun s => { s with ids := s.ids.insert id }
  | .app f a => walk f; walk a
  | .mdata _ v | .proj _ _ v => walk v
  | .forallE n type body bi =>
    -- A function type depends on its domain, even if it expects a proof.
    walk type
    Meta.withLocalDecl n bi type fun x => walk (body.instantiate1 x)
  | .lam n type body bi =>
    unless ← Meta.isProp type do walk type
    Meta.withLocalDecl n bi type fun x => walk (body.instantiate1 x)
  | .letE n type val body _ =>
    unless ← Meta.isProp type do
      walk type
      walk val
    Meta.withLetDecl n type val fun x => walk (body.instantiate1 x)
  | _ => return

/-- Lean creates new local IDs for the already elaborated header when entering the
body. Associate these IDs with the original binder positions, never with spelling. -/
structure Pending where
  header : Option Span := none
  lctx : LocalContext := {}
  params : Array (FVarId × Span) := #[]

structure BodyWork where
  name : Name
  ctx : ContextInfo
  body : Term.BodyInfo
  entry : Pending

structure Evidence where
  spans : Array Span := #[]
  missing : Nat := 0
  unfinishedCheckEnd : Nat := 0
  awaiting : Std.HashMap Name Pending := {}
  bodies : List BodyWork := []

def binder (s : Evidence) (ctx : ContextInfo) (ti : TermInfo) : IO Evidence := do
  let some name := ctx.parentDecl? | return s
  let some entry := s.awaiting[name]? | return s
  let .fvar id := ti.expr | return s
  if let some nested := ti.lctx.auxDeclToFullName.get? id then
    if name != nested && name.isPrefixOf nested then
      return { s with awaiting := s.awaiting.insert nested { lctx := ti.lctx } }
  let some header := entry.header | return s
  let some atBinder := spanOf "unusedDataBinder" ti.stx | return s
  unless header.start ≤ atBinder.start && atBinder.stop ≤ header.stop do return s
  let data ← ti.runMetaM ctx do
    let decl ← id.getDecl
    return decl.binderInfo.isExplicit && !(← Meta.isProp decl.type)
  let params := if data then entry.params.push (id, atBinder) else entry.params
  let updated := { entry with params, lctx := ti.lctx }
  return { s with awaiting := s.awaiting.insert name updated }

/-- Replay the elaborated header on the very locals that Lean introduced for the
body. Stop when the header ends, even when the function returns a function.
The type of the auxiliary declaration still contains optParam defaults. -/
private def signatureUses (work : BodyWork) : MetaM (Option DataRefs) := do
  let lctx := work.entry.lctx
  let mut type? := none
  let mut xs : Array Expr := #[]
  let mut refs : Uses := {}
  let mut matched := 0
  for d in lctx do
    if d.isAuxDecl then
      if lctx.auxDeclToFullName.get? d.fvarId == some work.name then
        type? := some (← instantiateMVars d.type)
      continue
    let some type := type? | continue
    let .forallE _ domain body _ := type.consumeMData | return none
    let (_, more) ← (observe (domain.instantiateRev xs) domain.hasSorry).run refs
    refs := more
    xs := xs.push (mkFVar d.fvarId)
    type? := some body
    if d.binderInfo.isExplicit && !(← Meta.isProp d.type) then
      let some (id, _) := work.entry.params[matched]? | return none
      if id != d.fvarId then return none
      matched := matched + 1
  let some result := type? | return none
  if matched != work.entry.params.size then return none
  let (_, finalRefs) ← (observe (result.instantiateRev xs) false).run refs
  return some finalRefs.toDataRefs

private def dataRefs (env : Environment) (work : BodyWork) (helpers : Helpers) : IO DataRefs := do
  let some v := work.body.value? | return { incomplete := true }
  work.ctx.runMetaM work.entry.lctx do
    let value ← instantiateMVars v
    let holes := value.hasSorry || value.hasExprMVar || !helpers.isEmpty
    if !holes && work.entry.header.isSome && work.entry.params.isEmpty then return {}
    let expr := restoreLevels env value
    let (_, uses) ← (observe expr holes helpers).run {}
    return uses.toDataRefs

private def programSpans (work : BodyWork) (header : Span) (refs : DataRefs) :
    IO (Array Span) := do
  let hole := { header with kind := "programHole" }
  if refs.placeholder then return #[hole]
  if refs.incomplete || work.entry.params.isEmpty then return #[]
  let some deps ← work.ctx.runMetaM work.entry.lctx (signatureUses work) | return #[]
  if deps.placeholder then return #[hole]
  if deps.incomplete then return #[]
  let mut spans := #[]
  for (id, loc) in work.entry.params do
    if !refs.ids.contains id && !deps.ids.contains id then spans := spans.push loc
  return spans

/-- The fold collects bodies in reverse visitation order. Inspect lifted helpers
before their enclosing declarations, within this command only. -/
def finishBodies (s : Evidence) (env : Environment) : IO Evidence := do
  let mut helpers : Helpers := {}
  let mut spans := s.spans
  let mut missing := s.missing
  for work in s.bodies do
    let helper := work.entry.header.isNone
    -- Logical bodies cannot tell us how external implementations use parameters.
    if isExtern env work.name || (Compiler.getImplementedBy? env work.name).isSome then continue
    try
      let refs ← dataRefs env work helpers
      if helper then
        helpers := helpers.insert work.name refs
      else if let some header := work.entry.header then
        spans := spans ++ (← programSpans work header refs)
    catch _ =>
      if helper then helpers := helpers.insert work.name { incomplete := true }
      missing := missing + 1
  return { spans, missing }

def accumulate (s : Evidence) (ctx : ContextInfo) (env : Environment) (info : Info) :
    IO Evidence := do
  let mut s := s
  if let .ofTermInfo ti := info then
    if ti.isBinder then return ← binder s ctx ti
    if ti.stx.isOfKind ``Lean.Parser.Term.letrec then
      s := { s with spans := s.spans ++ (← localHelpers ctx env ti) }
  if let some body := Term.getBodyInfo? info then
    let some name := ctx.parentDecl? | return s
    let some entry := s.awaiting[name]? | return s
    return { s with bodies := ⟨name, ctx, body, entry⟩ :: s.bodies }
  let some span ← classify ctx env info | return s
  -- A complete proof can be the last argument in a broken outer
  -- expression. Consult Lean's parser only at the unfinished command's
  -- tail. Checking every proof subtree would repeat work in large terms.
  if span.kind == "term" && span.stop == s.unfinishedCheckEnd then
    if let .ofTermInfo ti := info then
      if ti.stx.hasMissing then
        return { s with spans := s.spans.push { span with kind := "incompleteProof" } }
  s := { s with spans := s.spans.push span }
  if span.kind == "incompleteGuard" then
    return { s with unfinishedCheckEnd := span.stop }
  if span.kind == "program" then
    if let .ofCustomInfo ci := info then
      if let some d := ci.value.get? Term.DeclValueInfo then
        return { s with awaiting := s.awaiting.insert d.declName { header := some span } }
  return s

def inspect (s : Command.State) : IO (Array Span × Nat) := do
  let mut result : Evidence := {}
  for tree in s.infoState.trees do
    result ← tree.foldInfoM (init := result) fun ctx info acc => do
      try
        accumulate acc ctx s.env info
      catch _ =>
        -- Unresolved metavariables on recovery trees are not evidence of non-use.
        return { acc with missing := acc.missing + 1 }
    result ← finishBodies result s.env
  return (result.spans, result.missing)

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

/-- The elaborator stores a field default as a separate definition, even when
no constructor in this module uses it. Exclude inherited and proof defaults. -/
private def defaultHole (ctx : ContextInfo) (name : Name) : IO Bool := do
  for field in getStructureFieldsFlattened ctx.env name do
    let some fn := getDefaultFnForField? ctx.env name field | continue
    let some decl := ctx.env.find? fn | continue
    let some value := decl.value? | continue
    unless value.hasSorry do continue
    let found ← ctx.runMetaM {} do
      let (_, refs) ← (observe value true).run {}
      return refs.placeholder
    if found then return true
  return false

/-- Structures and inductive declarations have no DeclValueInfo body. Inspect the
kernel result sort at the source name, restricted to this module's declarations. -/
def inductives (env : Environment) (file : FileMap) : IO (Array Span × Nat) := do
  let ctx : ContextInfo := {
    env, mctx := {}, options := {}, fileMap := file, ngen := {}, parentDecl? := none }
  let mut spans := #[]
  let mut missing := 0
  for (name, info) in env.constants.map₂ do
    let .inductInfo _ := info | continue
    let some ranges := declRangeExt.find? env name | continue
    let head := ranges.selectionRange
    let first := (file.ofPosition head.pos).byteIdx
    let stop := (file.ofPosition head.endPos).byteIdx
    if first < stop then
      let kind := if info.type.getForallBody.isProp then "proof" else "program"
      spans := spans.push ⟨kind, first, stop⟩
      if kind == "program" && isStructure env name then
        try
          if ← defaultHole ctx name then spans := spans.push ⟨"programHole", first, stop⟩
        catch _ =>
          missing := missing + 1
  return (spans, missing)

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
    let (types, missed) ← inductives state.commandState.env ctx.fileMap
    spans := ranges ++ types
    missing := count + missed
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

/-
Compare #guard positions using the pinned Lean parser. Load only the
standard toolchain. No selected module or project plugin is elaborated.
A custom grammar can cause parse errors. Record these files separately.
-/
import Lean

open Lean

private def commandGuard? (cmd : Syntax) : Option Syntax := do
  -- #guard_msgs and local options can wrap a command. Avoid descending
  -- into terms and quoted syntax, where the same words are just data.
  let mut current := cmd
  while current.isOfKind ``Lean.Parser.Command.in || current.isOfKind ``Lean.guardMsgsCmd do
    current ← current.getArgs.back?
  guard (current.isOfKind ``Lean.Parser.Command.guardCmd)
  return current

private def inspectFile (env : Environment) (path : String) : IO Json := do
  let text ← IO.FS.readFile path
  let input := Parser.mkInputContext (text.dropPrefix "\uFEFF").copy path
  let (_, first, log) ← Parser.parseHeader input
  let mut state := first
  let mut messages := log
  let mut positions := #[]
  repeat
    let (cmd, next, nextLog) := Parser.parseCommand input {env, options := {}} state messages
    messages := nextLog
    if Parser.isTerminalCommand cmd then break
    if let some check := commandGuard? cmd then
      if let some start := check.getPos? then
        let pos := input.fileMap.toPosition start
        positions := positions.push #[pos.line, pos.column + 1]
    if next.pos <= state.pos then throw <| IO.userError s!"Parser stopped in {path}"
    state := next
  return Json.mkObj [("path", toJson path), ("checks", toJson positions),
    ("parseErrors", toJson messages.hasErrors)]

unsafe def main (args : List String) : IO Unit := do
  Lean.searchPathRef.set (← Lean.getBuiltinSearchPath (← Lean.findSysroot))
  Lean.enableInitializersExecution
  let env ← importModules (loadExts := true) #[{module := `Init}] {}
  for file in args do
    IO.println (← inspectFile env file).compress

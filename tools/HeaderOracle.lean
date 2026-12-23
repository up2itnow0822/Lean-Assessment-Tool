/-
Compare only actual header imports. No project is elaborated. Keep raw spellings
and one-based Unicode columns so quotation or location drift remains detectable.
-/
import Lean.Elab.Import
import Lean.Elab.ParseImportsFast

open Lean

private def location (input : Parser.InputContext) (name : Syntax) : IO Json := do
  let some start := name.getPos? | throw <| IO.userError "missing module position"
  let some stop := name.getTailPos? | throw <| IO.userError "missing module end"
  let text := input.inputString
  let pos := input.fileMap.toPosition start
  return Json.mkObj [
    ("name", toJson (text.extract (text.pos! start) (text.pos! stop))),
    ("line", toJson pos.line),
    ("column", toJson (pos.column + 1))]

private def reference (file : String) : IO Json := do
  let text ← IO.FS.readFile file
  let input := Parser.mkInputContext text file
  let (header, _, log) ← Parser.parseHeader input
  if log.hasErrors then throw <| IO.userError s!"Invalid header in {file}"
  let full := Elab.HeaderSyntax.imports header
  -- Keep the full parser authoritative. The fast approximation can reject
  -- a valid identifier such as all.Sail. Surface that disagreement separately.
  let fastMatches ← try
    let quick ← Lean.parseImports' text file
    pure (full.map (·.module) == quick.imports.map (·.module))
  catch _ => pure false
  let mut refs := #[]
  for item in header.raw[2].getArgs do
    if let `(Parser.Module.import| $[public%$_]? $[meta%$_]? import $[all%$_]? $id) := item then
      refs := refs.push (← location input id.raw)
  unless refs.size == (Elab.HeaderSyntax.imports header false).size do
    throw <| IO.userError s!"Missing explicit import in {file}"
  return Json.mkObj [
    ("path", toJson file), ("imports", toJson refs), ("fastMatches", toJson fastMatches)]

def main (args : List String) : IO Unit := do
  for file in args do
    IO.println (← reference file).compress

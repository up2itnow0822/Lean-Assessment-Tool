/-
Compare the source reader with every Unicode scalar accepted by the pinned
Lean lexer. The first column is a code point. The others are flags.
-/
import Init

open Lean

def main : IO Unit := do
  for i in [:0x110000] do
    let c := Char.ofNat i
    let first := isIdFirst c
    let rest := isIdRest c
    if first || rest then
      IO.println s!"{i} {first} {rest}"

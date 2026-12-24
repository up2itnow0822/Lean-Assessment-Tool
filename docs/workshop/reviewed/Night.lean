import Std

namespace Night

/-- The run number is public. Only observers can read the note. -/
structure Observation where
  runNumber : Nat
  restrictedNote : String

/-- Count the pauses between successive frames. Nat subtraction stops at zero. -/
def settlingSeconds (frames pause : Nat) : Nat :=
  (frames - 1) * pause

/-- Total seconds including the pauses between frames. -/
def duration (frames exposure pause : Nat) : Nat :=
  frames * exposure + settlingSeconds frames pause

/-- Discard a partial final minute. -/
def wholeMinutes (seconds : Nat) : Nat :=
  seconds / 60

/-- Allow a run only when the interlock is clear. -/
def ready (locked : Bool) : Bool :=
  !locked

/-- Build the line that visitors see on the display. -/
def publicLabel (entry : Observation) : String :=
  s!"Run {entry.runNumber}"

/-- Duration of the first queued exposure, if any. -/
def firstExposure (queue : List Nat) : Option Nat :=
  queue.head?

/-- Preview a scheduled run and its duration in whole minutes. -/
def preview (entry : Observation) (frames exposure pause : Nat) : String :=
  let minutes := wholeMinutes (duration frames exposure pause)
  s!"{publicLabel entry} · {minutes} min"

#guard settlingSeconds 0 7 == 0
#guard settlingSeconds 1 7 == 0
#guard settlingSeconds 4 7 == 21
#guard duration 4 30 7 == 141
#guard wholeMinutes 59 == 0 && wholeMinutes 60 == 1
#guard ready false && !(ready true)
#guard publicLabel ⟨8, "sample A"⟩ == publicLabel ⟨8, "sample B"⟩
#guard publicLabel ⟨8, "sample A"⟩ == "Run 8"
#guard firstExposure [] == none
#guard firstExposure [30, 15] == some 30
#guard preview ⟨8, "sample C"⟩ 4 30 7 == "Run 8 · 2 min"

theorem zeroFrames (pause : Nat) : settlingSeconds 0 pause = 0 := by
  simp [settlingSeconds]

end Night

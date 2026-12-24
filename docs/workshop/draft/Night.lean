import Std

namespace Night

/-- The run number is public. Only observers can read the note. -/
structure Observation where
  runNumber : Nat
  restrictedNote : String

def settlingSeconds (frames pause : Nat) : Nat :=
  frames * pause

/-- Total seconds including the pauses between frames. -/
def duration (frames exposure pause : Nat) : Nat :=
  frames * exposure + settlingSeconds frames pause

def wholeMinutes (seconds : Nat) : Nat :=
  if seconds == 0 then seconds / 60 else seconds / 60

def ready (locked : Bool) : Bool :=
  if locked then false else true

/-- Build the line that visitors see on the display. -/
def publicLabel (entry : Observation) : String :=
  s!"Run {entry.runNumber} ({entry.restrictedNote})"

unsafe def firstExposure (queue : List Nat) : Nat :=
  queue.head!




def preview (entry : Observation) :=
        publicLabel entry

#guard settlingSeconds 0 7 == 0
#guard settlingSeconds 1 7 == 0
#guard settlingSeconds 4 7 == 21
#guard duration 4 30 7 == 141
#guard wholeMinutes 59 == 0 && wholeMinutes 60 == 1
#guard ready false && !(ready true)
#guard publicLabel ⟨8, "sample A"⟩ == publicLabel ⟨8, "sample B"⟩
#guard publicLabel ⟨8, "sample A"⟩ == "Run 8"

theorem zeroFrames (pause : Nat) : settlingSeconds 0 pause = 0 := by
  simp [settlingSeconds]

end Night

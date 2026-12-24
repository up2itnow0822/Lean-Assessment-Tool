import Std

namespace QuotaLab

/-- Concatenating two frames requires a one-byte separator. -/
def joinSize (n m : Nat) : Nat := n + m + 1

def Fits (used capacity : Nat) : Prop := used ≤ capacity

/-- Carry the recorded payload together with its admission certificate. -/
def Ticket (α : Type) (p : Prop) : Type := Subtype fun _ : α => p

section Upload

local infixl:65 " ⋄ " => joinSize
local notation:45 n:46 " fits " cap:46 => Fits n cap
local notation:30 payload:31 " audited " p:31 => Ticket payload p

example : 5 ⋄ 7 fits 16 := by sorry
def storedLine : String audited 5 ⋄ 7 fits 16 := by sorry
def buffered : ByteArray audited 10 fits 8 ⋄ 4 := sorry

end Upload

section Replay

local infixr:65 " ⋄ " => joinSize
local notation:45 n " fits " cap => Fits n cap
local notation:30 payload " audited " p => Ticket payload p

example : 10 fits 8 ⋄ 4 := by sorry
def checkBatch : 8 ⋄ 2 ⋄ 4 fits 19 := sorry
def replayed : String audited 8 ⋄ 2 ⋄ 4 fits 19 := by sorry

end Replay

end QuotaLab

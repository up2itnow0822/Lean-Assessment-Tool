import Std

namespace PacketLab

universe u v

/-- A source that can be populated guarantees a populated target. -/
def Enables (α : Sort u) (β : Sort v) : Prop :=
  Nonempty α → Nonempty β

/-- Payload and metadata may each be ordinary values or certificates. -/
def Packet (α : Sort u) (β : Sort v) : Type (max u v) :=
  PLift α × PLift β

section TightPacket

local infixl:65 " ⊚ " => Packet
local notation:50 a:51 " enables " b:51 => Enables a b

def tightSource : String ⊚ Nat enables Bool := by sorry
def tightTarget : String enables Nat ⊚ Bool := by sorry
example : String ⊚ (Nat enables Bool) := sorry

end TightPacket

section LoosePacket

local infixr:35 " ⊚ " => Packet
local notation:50 a:51 " enables " b:51 => Enables a b

def looseSource : String ⊚ Nat enables Bool := by sorry
def looseTarget : String enables Nat ⊚ Bool := by sorry
example : (String ⊚ Nat) enables Bool := sorry

end LoosePacket

section DefaultSlots

local infixr:35 " ⊚ " => Packet
local notation:50 a " enables " b => Enables a b

def defaultSource : String ⊚ Nat enables Bool := by sorry
def defaultTarget : String enables Nat ⊚ Bool := by sorry
example : String enables Nat ⊚ Bool ⊚ Char := sorry

end DefaultSlots

section LeftChain

local infixl:50 " ⊚ " => Packet
local notation:50 a:50 " enables " b:51 => Enables a b

def leftSource : String ⊚ Nat enables Bool := by sorry
def leftTarget : String enables Nat ⊚ Bool := by sorry
example : String enables Nat ⊚ Bool enables Char := sorry

end LeftChain

section RightChain

local infixr:50 " ⊚ " => Packet
local notation:50 a:51 " enables " b:50 => Enables a b

def rightSource : String ⊚ Nat enables Bool := by sorry
def rightTarget : String enables Nat ⊚ Bool := by sorry
example : String ⊚ Nat enables Bool ⊚ Char := sorry

end RightChain

section TaggedContracts

local infixl:50 " enables " => Enables
local notation:50 a:50 " ⊚ " b => Packet a b

def bothTagged : String enables Nat ⊚ Bool enables Char := by sorry
example : String ⊚ Nat := sorry
example : String enables Nat := sorry

end TaggedContracts

end PacketLab

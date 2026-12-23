import Std

namespace Dispatch

def first (queue : List String) : String :=
  queue.head!

def active (flag : Bool) : Bool :=
  if flag then true else false

unsafe def asNumber (flag : Bool) : Nat :=
  unsafeCast flag

def stamp (n : Nat):String :=
  toString n

theorem active_proof (b : Bool) : active b = b := by
  cases b <;> rfl

end Dispatch

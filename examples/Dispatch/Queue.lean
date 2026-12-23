import Std

namespace Dispatch

/-- Return the first label, if any, without changing the queue. -/
def nextLabel (queue : List String) : Option String :=
  queue.head?

/-- Count the remaining labels after dispatching one parcel. -/
def remaining (queue : List String) : Nat :=
  queue.length - 1

theorem noLabel : nextLabel [] = none := by
  rfl

end Dispatch

import Std

namespace Parcel

/-- A parcel awaiting dispatch. -/
structure Package where
  tracking : String
  priority : Bool
  deriving Inhabited

def nextPackage (queue : List Package) : Package :=
  queue.head!

def isPriority (p : Package) : Bool :=
  if p.priority then true else false

unsafe def packId (id : UInt64) : UInt64 :=
  unsafeCast id

def label (p : Package):String :=
  p.tracking

theorem label_matches (p : Package) : label p = p.tracking := by
  rfl

end Parcel

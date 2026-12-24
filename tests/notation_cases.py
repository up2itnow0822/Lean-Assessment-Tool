"""Original paired Lean examples. § marks a proof, sorry marks a missing program value."""

JUDGMENTS = """def Fits (n m : Nat) : Prop := m ≤ n
abbrev Ticket (x : Nat) (_ : Prop) : Type := Fin (x + 1)
infix:10 " <~ " => Nat.add
infixr:8 " ;; " => Nat.add
notation:10 n " ⊢ " a => Fits n a
example : 8 ⊢ 1 <~ 2 := §
example : 8 ⊢ 1 <~ 2 ;; 3 <~ 1 := §
notation:10 x " ⤇ " p => Ticket x p
example : 1 ⤇ 2 = 2 := sorry
example : 1 ⤇ 1 ≤ 1 := sorry
example : 1 ⤇ 3 ⊢ 1 := sorry
example : 1 <~ 2 ⊢ 3 := §
abbrev Rule := Nat → Prop
def Stronger (p q : Rule) := ∀ x, p x → q x
def Change (p : Rule) (n : Nat) (q : Rule) := ∀ x, p x → q (x+n)
notation:10 p " ⊲ " q => Stronger p q
notation:10 "⊧" " {{" p "}} " n " {{" q "}}" => Change p n q
example : (fun n => n = 1) ⊲ (fun n => n > 0) := §
example : ⊧ {{ fun n => n = 1 }} 2 {{ fun n => n = 3 }} := §
inductive Path (r : Nat → Nat → Prop) : Nat → Nat → Prop where
  | once : r n m → Path r n m
abbrev FitsChain := Path Fits
notation:12 x "~~>" y => Fits x y
notation:12 x "~~>*" y => Path Fits x y
notation:12 x "~~>⁺" y => FitsChain x y
example : 3 ~~>* 2 := §
example : 4 ~~>⁺ 2 := §
def other : Nat := sorry
"""


WRAPPERS = """def Allows (n m : Nat) : Prop := n ≤ m
def Size (n m : Nat) : Type := Fin (n + m + 1)
def Receipt (_ : Prop) : Type := Nat
def Condition (p : Prop) : Prop := p
def Attached (_ : Prop) (_ : Nat) : Type := Nat
def Bound (n : Nat) (_ : Prop) : Prop := n = 0
def Under (_ : Prop) (_ : Prop) : Type := Nat
section
local prefix:20 "proofOf " => Condition
local prefix:20 "ticketFor " => Receipt
local infix:45 " admits " => Allows
example : proofOf 1 = 1 := §
example : ticketFor 1 = 1 := sorry
example : proofOf 1 admits 1 := §
example : ticketFor 1 admits 1 := sorry
end
section
local postfix:20 " isEnough" => Condition
local postfix:20 " asTicket" => Receipt
local infix:45 " admits " => Allows
example : 1 = 1 isEnough := §
example : 1 = 1 asTicket := sorry
example : 1 admits 1 isEnough := §
example : 1 admits 1 asTicket := sorry
end
section
local notation:20 "batch " p " rows " n => Attached p n
local notation:20 n " gatedOn " p " readyNow" => Bound n p
local notation:20 "both " p " plus " q => Under p q
example : batch 0 = 0 rows 3 := sorry
example : 2 gatedOn 1 = 1 readyNow := §
example : both 1 = 1 plus 2 ≤ 2 := sorry
end
section
local infix:50 " implies2 " => Allows
local notation "batch " p " rows " n => Attached p n
example : batch 1 implies2 2 rows 1 := sorry
end
section
local infix:50 " ranked " => Size
local notation "numbers " n " below " m => Allows n m
example : numbers 1 below 3 := §
example : 1 ranked 3 := sorry
end
"""


CHAINS = """def Similar (x y : Option Nat) : Prop := x = y
def Store (_ _ : Option Nat) : Type := Nat
section
local infix:50 " ∽ " => Similar
local instance : AndThen (Option Nat) where
  andThen x next := x.bind (fun _ => next ())
example : some 1 >>= some ∽ some 1 >>= some := §
example : Nat.succ <$> some 2 ∽ some 3 := §
example : some Nat.succ <*> some 2 ∽ some 3 := §
example : some 2 <* some 1 ∽ some 2 := §
example : some 1 *> some 2 ∽ some 2 := §
example : some 1 >> some 2 ∽ some 2 := §
example : some =<< some 2 ∽ some 2 := §
end
section
local infix:50 " ∽ " => Store
example : some 1 >>= some ∽ some 1 >>= some := sorry
example : Nat.succ <$> some 2 ∽ some 3 := sorry
example : some Nat.succ <*> some 2 ∽ some 3 := sorry
end
"""


ALIASES = """abbrev Ready := Nat → Prop
abbrev Can := Ready
abbrev Explicit : Type := Nat → Prop
def Cover (p q : Can) := ∀ n, p n → q n
def ExtendsR (p q : Explicit) := ∀ n, p n → q n
def Has (_ : Ready) : Type := Nat
section
local infix:35 " ranks " => Cover
local infix:35 " extendsQQ " => ExtendsR
example : (fun n => n = 0) ranks (fun _ => True) := §
example : (fun n => n = 0) extendsQQ (fun _ => True) := §
example : Can := sorry
example : Ready := sorry
def pred : Ready := sorry
example : pred 3 := §
example : Has pred := sorry
end
namespace Local
abbrev Ready := Nat → Type
def Cover (p _ : Ready) := p 1
local infix:35 " ranks " => Cover
example : (fun _ => Nat) ranks (fun _ => Nat) := sorry
end Local
section
variable (Ready : Nat → Type)
example : Ready 0 := sorry
end
def build (Can : Type 1) : Can := sorry
example : build Type := sorry
"""

CONTEXT = """section
variable (capacity : Nat)
def Enough (used : Nat) : Prop := used ≤ capacity
local infix:45 " accepts " => Enough
example : 5 accepts 3 := §
end
section
variable {α : Type}
def EqualItems (x y : α) : Prop := x = y
local infix:45 " agreesWith " => EqualItems
example : 1 agreesWith 1 := §
end
def Fits (used : Nat) : Prop := used ≤ 7
local prefix:max "allowed " => Fits
example : Decidable allowed 2 := sorry
example : Decidable allowed 2 = Decidable allowed 2 := §
example : allowed 2 := §
namespace Inc
scoped notation "stepFor" => Nat.succ
end Inc
open scoped Inc
example : stepFor 0 = 1 := §
section
local infixr:70 (priority:=high) "." => Nat.add
example : compare 0 0 = .eq := §
example : (3 . 2) = 5 := §
end
abbrev Rule := Nat → Prop
def pick {Rule} (x : Rule) : Rule := x
def use (Rule) (x : Rule) : Rule := x
def choose Rule (x : Rule) : Rule := x
def fromDefault {Rule} [Inhabited Rule] : Rule := default
example : pick Nat := sorry
example : use Type Nat := sorry
example : choose Type Nat := sorry
example : fromDefault (Rule := Type) := sorry
"""

PRODUCTS = """def Fits (used cap : Nat) : Prop := used ≤ cap
local infix:45 " fits " => Fits
local infixl:65 " adds " => Nat.add
example : Nat ×' 1 adds 2 fits 5 := sorry
example : 1 adds 2 fits 5 ×' Nat := sorry
example : Nat ⊕' 1 adds 2 fits 5 := sorry
example : 1 adds 2 fits 5 ⊕' Nat := sorry
example : 1 adds 2 fits 5 ×' 3 fits 7 := §
example : 1 adds 2 fits 5 ⊕' 3 fits 7 := sorry
example : True ×' True := §
example : True ⊕' True := sorry
example : PProd (2 fits 3) True := §
example : PProd (2 fits 3) String := sorry
example : 0 = 0 ×' 1 = 1 ×' True := §
example : 0 = 0 ×' 1 = 1 ×' Nat := sorry
example : True ×' (Nat ⊕' False) := sorry
example : 0 = 0 ⊕' 1 = 1 := sorry
local notation:20 "ticket " p:21 " including " n:21 => PProd p n
example : ticket 1 adds 2 fits 5 including Nat := sorry
example : ticket 1 adds 2 fits 5 including Nat = Nat := §
namespace Alternatives
abbrev PProd (_ _ : Prop) : Type := Nat
example : PProd True False := sorry
example : _root_.PProd True False := §
end Alternatives
"""

QUANTIFIED = """def Within (x y : Nat) : Prop := x ≤ y
local infix:45 " withinBound " => Within
def Table (_ _ : Type) : Type := Nat
local infix:55 " beside " => Table
example : ∃ p : Nat × Nat, p.1 = p.2 := §
example : exists p : Nat × Nat, p.1 = p.2 := §
example : ∃ p : Nat ⊕ Nat, p = p := §
example : ∃ p : Nat ⊕' Nat, p = p := §
example : ∃ p : Nat ×' Nat, p = p := §
example : ∃ p : Nat beside Nat, p withinBound 3 := §
example : ∃ f : Nat → Nat, f 0 withinBound 2 := §
example : ∃ p : Nat × Nat, ∃ q : Nat ⊕ Nat, p = p ∧ q = q := §
example : ∀ x : Nat, ∃ y : Nat × Nat, x withinBound y.1 := §
example : True ×' ∃ p : Nat × Nat, p.1 = p.2 := §
example : (∃ p : Nat × Nat, p.1 = p.2) ×' True := §
example : Nat ×' ∃ p : Nat × Nat, p.1 = p.2 := sorry
example : (∃ p : Nat × Nat, p.1 = p.2) ×' Nat := sorry
example : Decidable (∃ p : Nat × Nat, p.1 = p.2) := sorry
example : (x : Nat) ×' (y : Nat) ×' x > y := sorry
example : Nat ⊕' ∃ n : Nat, n withinBound 4 := sorry
example : (∃ p : Nat × Nat, p.1 = p.2) → Nat := sorry
"""

APPLICATION = """def Below (n : Nat) : Prop := n < 7
def Package (_ _ : Prop) : Type := Nat
local prefix:max "approved " => Below
local notation "packetFlag" => True
local notation "uLen" => 1
local notation "vLen" => 1
example : And approved 1 approved 2 := §
example : And packetFlag packetFlag := §
example : Nat.add uLen vLen = 2 := §
example : Nat.add (Nat.add uLen vLen) uLen = 3 := §
example : Iff approved 1 approved 2 := §
example : And approved 1 True := §
example : And True approved 1 := §
example : Package approved 1 approved 2 = Nat := §
example : Package approved 1 approved 2 := sorry
example : PProd packetFlag packetFlag := §
example : PProd approved 1 approved 2 := §
example : PSum approved 1 approved 2 := sorry
example : PProd Nat approved 1 := sorry
example : PProd approved 1 Nat := sorry
example : @PProd (approved uLen) approved vLen := §
example : PProd packetFlag (Package approved 1 approved 2) := sorry
"""

PARAMETERIZED = """section
variable (capacity : Nat)
inductive Enough (used : Nat) : Prop where
  | ok (cert : used ≤ capacity)
local infix:45 " accepts " => Enough
example : 5 accepts 3 := §
inductive Transfer : Nat → Prop where
  | ok (used : Nat) (cert : used ≤ capacity) : Transfer used
local infix:45 " transfers " => Transfer
example : 5 transfers 3 := §
structure Clearance (used : Nat) : Prop where
  cert : used ≤ capacity
local infix:45 " clears " => Clearance
example : 5 clears 3 := §
structure Tracking (used : Nat) : Type where
  info : String
  cert : used ≤ capacity
local infix:45 " tracks " => Tracking
example : 5 tracks 3 := sorry
inductive DefaultLabel (used : Nat) : Prop where
  | capacity (cert : used ≤ 5)
local prefix:45 "defaultLabel " => DefaultLabel
example : defaultLabel 0 := §
inductive Limited (used : Nat) : Prop where
  | ok (capacity : Nat) (cert : used ≤ capacity)
local prefix:45 "limited " => Limited
example : limited 0 := §
structure Flags (used : Nat) : Prop where
  capacity : used ≤ 3
local prefix:45 "flagged " => Flags
example : flagged 0 := §
end
section
variable {capacity : Nat}
inductive Valid (used : Fin capacity) : Prop where
  | ok (cert : used.val < capacity)
local prefix:45 "valid " => Valid
example : valid (3 : Fin 5) := §
end
section
variable (width : Nat) (offset : Fin width)
inductive Echo (n : Nat) : Prop where
  | ok (cert : n ≤ offset.val)
local notation:45 x:46 " echoes " y:46 " atMost " z:46 => Echo x y z
example : 5 echoes (3 : Fin 5) atMost 2 := §
end
"""

NOTATION = """def ExactFit (used limit : Nat) := ∃ extra, used + extra = limit
section
local infix:50 " | " => ExactFit
def Together (x y cap : Nat) := cap | x + y
notation a " ≋ " b " (cap " n ")" => Together a b n
inductive Labelled : Nat → Nat → Prop where
  | assign (n : Nat) : Labelled n n
notation:40 "⊢ " n " : " m => Labelled n m
example : 2 | 6 := §
example (n : Nat) : 4 | n → 2 | n := §
example : 3 ≋ 4 (cap 7) := §
example : ⊢ (Nat.succ 0) : 1 := §
example : Decidable (2 | 3) := sorry
end
def previous : Nat → Nat
  | 0 => sorry
  | n + 1 => n
def constant : Nat → Nat := fun | _ => sorry
"""

BINDING_FORMS = """section
variable (n : Nat)
inductive Good (x : Nat) : Prop where
  | ok (cert : exists n : Nat, n = x)
local prefix:45 "good " => Good
example : good 2 := §
structure Strong (x : Nat) : Prop where
  cert : exists n : Nat, n = x
local prefix:45 "strong " => Strong
example : strong 2 := §
inductive Stronger (x : Nat) : Prop where
  | ok (cert : exists t : Nat, t = x + n)
local infix:45 " strongAt " => Stronger
example : 3 strongAt 2 := §
inductive Every (x : Nat) : Prop where
  | ok (cert : forall n : Nat, n = x)
local prefix:45 "everyValid " => Every
example : everyValid 2 := §
def Capacity (x : Nat) : Prop := exists n : Nat, n = x
local prefix:45 "capacity " => Capacity
example : capacity 2 := §
def Limit (x : Nat) : Prop := exists t : Nat, t = x + n
local infix:45 " canReach " => Limit
example : 3 canReach 2 := §
example : Decidable (capacity 3) := sorry
end
"""

QUANTIFIER_FORMS = """def Ticket (α β : Type) : Type := α × β
def Accepts (n : Nat) (p : Nat → Prop) : Prop := p n
section
local notation "∃ₜ " a ", " b => Ticket a b
local notation "∃ᵣ " x " satisfies " p => Accepts x p
example : ∃ₜ Nat, Bool := sorry
example : (∃ₜ Nat, Bool) ×' True := sorry
example : ∃ᵣ 3 satisfies (fun n => n = 3) := §
example : ∃ pair : Nat × Bool, pair.1 = 0 := §
example : ∃ x, x = 1 := §
example : ∃x, x = 1 := §
end
section
local notation "∃' " a ", " b => Ticket a b
example : ∃' Nat, Bool := sorry
example : ∃ n : Nat, n = 2 := §
end
section
local notation "∃! " a ", " b => Ticket a b
example : ∃! Nat, Bool := sorry
example : ∃ n : Nat, n = 2 := §
end
section
local notation "exists! " a ", " b => Ticket a b
example : exists! Nat, Bool := sorry
example : exists n : Nat, n = 2 := §
end
section
local notation (priority := high) "∃ " a ", " b => Ticket a b
example : ∃ Nat, Bool := sorry
example : ∃ p : Nat × Nat, p.1 = p.2 := §
end
example : ∃ p : Nat × Nat, p.1 = p.2 := §
"""

EMBEDDED_NOTATION = """def Enough (m n : Nat) : Prop := m ≤ n
def Check (m : Nat) : Prop := m ≤ 5
def Batch (m : Nat) : Type := Fin (m+1)
section
local infix:45 " ∃ₚ " => Enough
example : 2 ∃ₚ 4 := §
example : (2 ∃ₚ 4) ×' True := §
example : Decidable (2 ∃ₚ 4) := sorry
end
section
local prefix:max "∃ₚ " => Check
example : ∃ₚ 4 := §
example : Decidable ∃ₚ 4 := sorry
example : Decidable ∃ₚ 4 = Decidable ∃ₚ 4 := §
example : And ∃ₚ 4 ∃ₚ 2 := §
end
section
local prefix:max "∃ₜ " => Batch
example : ∃ₜ 4 := sorry
example : ∃ₜ 4 = ∃ₜ 4 := §
example : ∃ₜ 4 ×' True := sorry
end
"""

OUTER_FORMS = """def Ticket (α β : Type) : Type := α × β
def FitsTwo (x y : Nat) : Prop := x ≤ y
def Receipt (_ : Prop) (α : Type) : Type := α
section
local notation:60 "∃ₜ " a ", " b:61 => Ticket a b
local notation:60 "∃ₚ " a ", " b:61 => FitsTwo a b
local infix:30 " stores " => Receipt
example : ∃ₜ Nat, Bool = ∃ₜ Nat, Bool := §
example : ∃ₜ Nat, Bool := sorry
example : (∃ₜ Nat, Bool) = (∃ₜ Nat, Bool) := §
example : ∃ₚ 2, 3 ×' Nat := sorry
example : Nat ×' ∃ₚ 2, 3 := sorry
example : ∃ₚ 2, 3 ⊕' True := sorry
example : ∃ₚ 2, 3 ×' ∃ₚ 1, 4 := §
example : ∃ₚ 2, 3 stores Nat := sorry
example : ∃ₚ 2, 3 := §
example : ∃ₚ 2, 3 ∧ ∃ₚ 1, 2 := §
example : ∃ₚ 2, 3 ↔ ∃ₚ 1, 2 := §
example : ∃ₜ Nat, Bool × ∃ₜ String, Unit := sorry
example : ∃ₚ 2, 3 stores ∃ₜ Nat, Bool := sorry
example : True ×' ∃ n : Nat, n = 1 := §
end
section
local notation "∃n " a ", " b => Ticket a b
example : ∃n Nat, Bool := sorry
example : ∃ n : Nat, n = 1 := §
example : ∃ n, n = 1 := §
example : ∃ n : Nat × Nat, n.1 = n.2 := §
example : ∃ /- break -/ n : Nat, n = 1 := §
example : True ×' ∃ n : Nat, n = 1 := §
example : True ×' ∃n Nat, Bool := sorry
end
section
local notation (priority := high) "∃ " a ", " b => Ticket a b
example : ∃ Nat, Bool := sorry
example : ∃ n : Nat × Nat, n.1 = n.2 := §
example : True ×' ∃ n : Nat, n = 1 := §
example : True ×' ∃ Nat, Bool := sorry
end
section
local notation:max "readyFor[" a ", " b "]" => FitsTwo a b
example : readyFor[2, 3] := §
example : readyFor[2, 3] ×' readyFor[3, 4] := §
example : readyFor[2, 3] ⊕' readyFor[3, 4] := sorry
example : readyFor[2, 3] ×' Nat := sorry
example : And readyFor[2, 3] readyFor[3, 4] := §
end
"""

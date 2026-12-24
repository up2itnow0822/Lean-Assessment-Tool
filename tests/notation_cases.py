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

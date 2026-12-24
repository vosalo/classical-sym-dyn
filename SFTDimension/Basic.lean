import Std

/-! Period lengths start at one. Character values are represented by natural
numbers in [0,n). A sign at length zero has no effect. -/
namespace SFTDimension

def offset (n : Nat) (b : Bool) : Nat := if b then n / 2 else 0

/-- XOR of the signs at n/2, n/4, ... down to the odd part.
For odd n this is the empty XOR. -/
def carry (ε : Nat → Bool) (n : Nat) : Bool :=
  if n = 0 then false
  else if n % 2 = 0 then (carry ε (n / 2)) ^^ (ε (n / 2))
  else false
termination_by n
decreasing_by omega

def Feasible (a c : Nat → Nat) : Prop :=
  ∃ ε : Nat → Bool, (∀ l, ε l = true → 2 ≤ a l) ∧
    ∀ n, 2 ≤ n → a n = 0 → c n = offset n (carry ε n)

end SFTDimension

import SFTDimension.HubClock

/-! Fixed-width little-endian fields and self-delimited unary headers. -/

namespace SFTDimension.Hub.Succinct.Bits

def field : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, n => decide (n%2 = 1) :: field w (n/2)

def takeField : Nat → List Bool → Option (Nat × List Bool)
  | 0, xs => some (0,xs)
  | _+1, [] => none
  | w+1, b :: xs => do
    let (n,ys) ← takeField w xs
    return (2*n + (if b then 1 else 0),ys)

@[simp] theorem field_length (w n : Nat) : (field w n).length = w := by
  induction w generalizing n <;> simp [field, *]

theorem read_field (w n : Nat) (xs : List Bool) (h : n < 2^w) :
    takeField w (field w n ++ xs) = some (n,xs) := by
  induction w generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [show n = 0 by omega]
    rfl
  | succ w ih =>
    rw [Nat.pow_succ] at h
    rw [field,List.cons_append,takeField,ih _ (by omega)]
    simp
    split <;> omega

def unary : Nat → List Bool
  | 0 => [false]
  | n+1 => true :: unary n

def takeUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => do
    let (n,ys) ← takeUnary xs
    return (n+1,ys)

@[simp] theorem unary_length (n : Nat) : (unary n).length = n+1 := by
  induction n <;> simp [unary, *]

@[simp] theorem read_unary (n : Nat) (xs : List Bool) :
    takeUnary (unary n ++ xs) = some (n,xs) := by
  induction n <;> simp [unary,takeUnary, *]

end SFTDimension.Hub.Succinct.Bits

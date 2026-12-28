import SFTDimension.Wheel

/-! Any full circuit of the tower acts once by its return matrix on each copy. -/
namespace SFTDimension.Shear.Wheel
variable {d n : Nat}

theorem read_before_wrap (A : Mat d d) (x : Vec (d*(n+1))) (k : Nat)
    (i j : Fin (n+1)) (h : i.val + k = j.val) :
    read ((tower n A).pow k x) i = read x j := by
  induction k generalizing i with
  | zero =>
    rw [Mat.pow_zero,show i = j from Fin.ext h]
  | succ k ih =>
    have val : (next i).val = i.val+1 := by
      simp only [next,if_neg (show i.val ≠ n by omega)]
    rw [Mat.pow_succ]
    change read (C n _ ((tower n A).pow k x)) i = _
    rw [read_C,if_neg (show (next i).val ≠ 0 by omega)]
    exact ih _ (by omega)

theorem read_circuit (A : Mat d d) (x : Vec (d*(n+1))) (i : Fin (n+1)) :
    read ((tower n A).pow (n+1) x) i = A (read x i) := by
  let z : Fin (n+1) := ⟨0,by omega⟩
  let last : Fin (n+1) := ⟨n,by omega⟩
  have turn (y : Vec (d*(n+1))) : read (tower n A y) last = A (read y z) := by
    have q : next last = z := by apply Fin.ext; simp [last,next,z]
    rw [tower,read_C,q,if_pos (show z.val = 0 from rfl)]
  have split := (tower n A).pow_add (i.val+1) (n-i.val) x
  rw [show i.val+1+(n-i.val) = n+1 by omega] at split
  rw [split,read_before_wrap A _ _ i last (by simp only [last]; omega),
    Mat.pow_succ,turn,read_before_wrap A _ _ z i (by simp [z])]

theorem tower_pow (n : Nat) (A : Mat d d) (k : Nat) :
    (tower n A).pow (k*(n+1)) = diag n (A.pow k) := by
  apply Mat.ext
  funext x
  apply ext
  intro i
  rw [diag,read_D]
  induction k with
  | zero => rw [Nat.zero_mul,Mat.pow_zero,Mat.pow_zero]
  | succ k ih => rw [Nat.succ_mul,Mat.pow_add,read_circuit,ih,Mat.pow_succ]

#print axioms tower_pow
end SFTDimension.Shear.Wheel

import SFTDimension.TransportCone

/-!
Binary height control for arbitrary rectangular signed factors.
The exponent grows additively under composition, including a dimension cost.
-/
namespace SFTDimension.Signed.Transport.Cone
variable {d e f D a b : Nat}
local infixl:70 " ⬝ " => ZMat.mul

def Mag (a : Nat) (M : ZMat d e) : Prop :=
  ∀ i j, (M.entry i j).natAbs ≤ 2^a

theorem Mag.mono {M : ZMat d e} (h : Mag a M) (le : a ≤ b) : Mag b M :=
  fun i j => Nat.le_trans (h i j) (Nat.pow_le_pow_right (by decide) le)

theorem Mag.mul {M : ZMat d e} {N : ZMat e f}
    (h : Mag a M) (g : Mag b N) (he : e ≤ D) :
    Mag (D+(a+b)) (M ⬝ N) := by
  intro i j
  rw [ZMat.formula, Nat.pow_add, Nat.pow_add]
  have est (l : List (Fin e)) :
      (l.map (fun k => M.entry i k * N.entry k j)).sum.natAbs ≤
        l.length * (2^a * 2^b) := by
    induction l with
    | nil => simp
    | cons k ks prev =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul (h i k) (g k j)) prev
  have t := est (List.finRange e)
  rw [List.length_finRange] at t
  exact Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.le_trans he (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem Mag.bound {M V : ZMat d e} (h : Mag a M) (v : Strict V) :
    Bound 1 M (↑(2^a:Nat)) V := by
  intro i j
  have h1 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ V.entry i j from v i j)
    (Int.natCast_nonneg (2^a : Nat))
  rw [Int.mul_one] at h1
  have := h i j
  rw [Int.one_mul]
  omega

theorem mag_strict {M : ZMat d e} (v : Strict M)
    (h : ∀ i j, M.entry i j ≤ (a:Int)) : Mag a M := by
  intro i j
  have := v i j
  have := h i j
  exact Nat.le_trans (show (M.entry i j).natAbs ≤ a by omega) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem mag_ones : Mag 0 (ones d e) := by
  intro i j
  simp [ones]

end SFTDimension.Signed.Transport.Cone

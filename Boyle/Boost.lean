import Boyle.Embed

/-! Making the two intertwining matrices strictly positive. -/
namespace RationalDescent

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- Every column of R contributes a positive summand to the corresponding
diagonal entry of S R, so it remains positive after multiplication by A. -/
lemma positive_from_columns {A : Matrix ι ι ℚ} {R : Matrix ι κ ℚ} {S : Matrix κ ι ℚ}
    (pa : Pos A) (nr : NN R) (ns : NN S) (hp : Pos (S * R)) : Pos (A * R) := by
  intro i j
  have hj := hp j j
  rw [Matrix.mul_apply] at hj ⊢
  obtain ⟨k, hk, h⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun k _ => mul_nonneg (ns j k) (nr k j))).mp hj
  exact Finset.sum_pos' (fun k _ => mul_nonneg (pa i k).le (nr k j))
    ⟨k, hk, mul_pos (pa i k) (pos_of_mul_pos_right h (ns j k))⟩

/-- Left multiplication of both intertwiners by the positive endpoints
raises the lag by two. -/
theorem boost [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι ι ℚ) (B : Matrix κ κ ℚ) (R : Matrix ι κ ℚ) (S : Matrix κ ι ℚ)
    (m : ℕ) (hm : 0 < m) (pa : Pos A) (pb : Pos B) (nr : NN R) (ns : NN S)
    (ar : A * R = R * B) (sb : S * A = B * S) (rs : R * S = A ^ m) (sr : S * R = B ^ m) :
    ∃ (R' : Matrix ι κ ℚ) (S' : Matrix κ ι ℚ), Pos R' ∧ Pos S' ∧
      A * R' = R' * B ∧ S' * A = B * S' ∧ R' * S' = A ^ (m+2) ∧ S' * R' = B ^ (m+2) := by
  refine ⟨A * R, B * S, positive_from_columns pa nr ns ?_,
    positive_from_columns pb ns nr ?_, ?_, ?_, ?_, ?_⟩
  · rw [sr]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact Presentation.pow_succ_pos B pb n
  · rw [rs]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact Presentation.pow_succ_pos A pa n
  · rw [Matrix.mul_assoc, ar]
  · rw [Matrix.mul_assoc, sb]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, ← ar, Matrix.mul_assoc, rs,
      ← pow_succ', ← pow_succ']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, sb, Matrix.mul_assoc, sr,
      ← pow_succ', ← pow_succ']

end RationalDescent

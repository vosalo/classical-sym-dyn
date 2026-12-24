import Boyle.Core

/-!
# Positive rational subdivisions

Split the image of the difference by a linear section and extend it to an
inner inverse. A single positive factorization of the concatenated matrix
then supplies factors at every subdivision point. All choices stay in ℚ.
-/

namespace RationalDescent
open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Every rational matrix has an inner inverse, including singular matrices. -/
private theorem innerInverse (D : Matrix ι ι ℚ) :
    ∃ H : Matrix ι ι ℚ, D * H * D = D := by
  classical
  let f := D.toLin'
  obtain ⟨g, hg⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨h, hh⟩ := g.exists_extend
  refine ⟨h.toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have he : h (f x) = g (f.rangeRestrict x) :=
    LinearMap.congr_fun hh (f.rangeRestrict x)
  change f (h (f x)) = f x
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

/-- One sufficiently large positive denominator preserves every positive
entry under a prescribed signed perturbation. -/
private theorem perturb (X D : Matrix ι κ ℚ) (hx : Pos X) (r : ℚ) :
    ∃ q : ℕ, r < (q : ℚ) ∧ 0 < (q : ℚ) ∧ Pos (X + (q : ℚ)⁻¹ • D) := by
  let ratio (ij : ι × κ) := -D ij.1 ij.2 / X ij.1 ij.2
  obtain ⟨m, hm⟩ := (Set.finite_range ratio).bddAbove
  obtain ⟨q, hq⟩ := exists_nat_gt (max m (max r 0))
  rcases max_lt_iff.mp hq with ⟨hmq, hq'⟩
  rcases max_lt_iff.mp hq' with ⟨hr, hpos⟩
  refine ⟨q, hr, hpos, fun i j => ?_⟩
  have h : -D i j / X i j < (q : ℚ) :=
    (hm (Set.mem_range_self (f := ratio) (i, j))).trans_lt hmq
  have h' := (div_lt_iff₀ (hx i j)).mp h
  change 0 < X i j + (q : ℚ)⁻¹ * D i j
  rw [← div_eq_inv_mul, ← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hpos]
  linarith only [h']

/-- J denotes the all-ones matrix. The identity
`(1 - J/q) * (1 + J/(q - n)) = 1` makes the right factor positive,
while taking q large keeps the left factor positive. -/
private theorem positiveSplit (Z : Matrix ι κ ℚ) (hz : Pos Z) :
    ∃ P M : Matrix κ κ ℚ, Pos (Z * P) ∧ Pos M ∧ (Z * P) * M = Z := by
  classical
  let J : Matrix κ κ ℚ := Matrix.of fun _ _ => 1
  let n : ℚ := Fintype.card κ
  obtain ⟨q, hqn, hq, ht⟩ := perturb Z (-(Z * J)) hz n
  let c : ℚ := ((q : ℚ) - n)⁻¹
  have hc : 0 < c := inv_pos.mpr (sub_pos.mpr hqn)
  have hc' : (q : ℚ)⁻¹ * (1 + c * n) = c := by
    rw [inv_mul_eq_iff_eq_mul₀ hq.ne']
    have hcn : ((q : ℚ) - n) * c = 1 := mul_inv_cancel₀ (sub_pos.mpr hqn).ne'
    linarith only [hcn]
  have hj : J * J = n • J := by
    ext i j
    simp [J, Matrix.mul_apply, n]
  let P := (1 : Matrix κ κ ℚ) - (q : ℚ)⁻¹ • J
  let M := (1 : Matrix κ κ ℚ) + c • J
  refine ⟨P, M, ?_, ?_, ?_⟩
  · unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    simpa only [smul_neg, sub_eq_add_neg] using ht
  · intro i j
    simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      J, Matrix.of_apply, mul_one]
    split <;> linarith
  · have hinv : P * M = 1 := by
      unfold P M
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
        Matrix.mul_one, Matrix.mul_smul, hj, smul_smul]
      have hsum : J + (c * n) • J = (1 + c * n) • J := by
        rw [add_smul, one_smul]
      rw [hsum, smul_smul, hc', add_sub_cancel_right]
    rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Factor the two endpoints through the same positive matrix. The two
blocks of P witness membership in the combined column span. -/
private theorem endpoints (A B : Matrix ι ι ℚ) (pa : Pos A) (pb : Pos B) :
    ∃ (T : Matrix ι (ι ⊕ ι) ℚ) (U V : Matrix (ι ⊕ ι) ι ℚ)
      (P Q : Matrix ι (ι ⊕ ι) ℚ),
      Pos T ∧ Pos U ∧ Pos V ∧ T = A * P + B * Q ∧ T * U = A ∧ T * V = B := by
  have hz : Pos (fromCols A B) := by
    rintro i (j | j)
    · exact pa i j
    · exact pb i j
  obtain ⟨P, M, ht, hm, he⟩ := positiveSplit _ hz
  refine ⟨fromCols A B * P, M.toCols₁, M.toCols₂, P.toRows₁, P.toRows₂,
    ht, fun i j => hm i (.inl j), fun i j => hm i (.inr j), ?_, ?_, ?_⟩
  · rw [← fromCols_mul_fromRows, fromRows_toRows]
  · exact congrArg Matrix.toCols₁ he
  · exact congrArg Matrix.toCols₂ he

omit [Fintype ι] in
private theorem nextSeg (A B : Matrix ι ι ℚ) (s d : ℚ) :
    seg A B s + d • (B - A) = seg A B (s + d) := by
  ext i j
  simp only [seg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring

/-- Each pair of consecutive points has compatible positive factors. The
correction applied to the second factor is the same at every step. -/
theorem cover : Cover := by
  intro ι _ A B pa pb hab
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    exact hab (Matrix.ext fun i _ => isEmptyElim i)
  obtain ⟨T, U, V, P, Q, pt, pu, pv, ht, hu, hv⟩ := endpoints A B pa pb
  obtain ⟨H, hh⟩ := innerInverse (B - A)
  let L := (V - U) * H
  have hl : T * (L * (B - A)) = B - A := by
    unfold L
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub T V U, hv, hu, hh]
  let X := Matrix.of fun i j => min (U i j) (V i j)
  have px : Pos X := fun i j => lt_min (pu i j) (pv i j)
  obtain ⟨q, _, hq, pq⟩ := perturb X (L * (B - A)) px 1
  let u (i : ℕ) := (i : ℚ) / q
  refine ⟨q, u, by simp [u], div_self hq.ne', ?_⟩
  intro i hi
  have hs : 0 ≤ u i := div_nonneg (Nat.cast_nonneg _) hq.le
  have hs' : u i ≤ 1 := by
    unfold u
    rw [div_le_iff₀ hq, one_mul]
    exact Nat.cast_le.mpr hi.le
  let S := (1 - u i) • U + u i • V
  have hmin (a b) : X a b ≤ S a b := by
    change X a b ≤ (1 - u i) * U a b + u i * V a b
    have hu' : X a b ≤ U a b := min_le_left _ _
    have hv' : X a b ≤ V a b := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left hv' hs]
  have ps : Pos S := fun a b => (px a b).trans_le (hmin a b)
  let S' := S + (q : ℚ)⁻¹ • (L * (B - A))
  have ps' : Pos S' := by
    intro a b
    exact (pq a b).trans_le (add_le_add (hmin a b) le_rfl)
  have hforward : T * S = seg A B (u i) := by
    unfold S
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hu, hv]
    rfl
  refine ⟨T, S, S', P, Q, (q : ℚ)⁻¹ • L, pt, ps, ps', ps.mul pt,
    ps'.mul pt, ht, hforward, ?_, ?_⟩
  · have hstep : u (i + 1) = u i + (q : ℚ)⁻¹ := by
      simp [u, add_div]
    unfold S'
    rw [Matrix.mul_add, hforward, Matrix.mul_smul, hl, nextSeg, hstep]
  · unfold S'
    rw [add_sub_cancel_left, Matrix.smul_mul]

end RationalDescent

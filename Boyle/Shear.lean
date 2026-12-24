import Boyle.Core

/-!
# Simultaneous shears

The same rational elementary similarity is applied at both endpoints.
The left subtraction preserves support. The right addition then copies
specified positive entries into new columns, with a precise support law.
-/

namespace RationalDescent
open Matrix
variable {ι : Type}

/-- Every source row has its support contained in each target row. -/
def Safe (p q : ι → Prop) (M : Matrix ι ι ℚ) : Prop :=
  ∀ i k j, p i → q k → 0 < M k j → 0 < M i j

/-- Exact support of the new matrix after a legal shear. -/
def Gain (p q : ι → Prop) (M L : Matrix ι ι ℚ) : Prop :=
  ∀ i j, 0 < L i j ↔ 0 < M i j ∨ q j ∧ ∃ x, p x ∧ 0 < M i x

variable [Fintype ι]

private theorem entryMulPos {A B : Matrix ι ι ℚ} (ha : NN A) (hb : NN B) (i j : ι) :
    0 < (A * B) i j ↔ ∃ k, 0 < A i k ∧ 0 < B k j := by
  rw [Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    (fun k _ => mul_nonneg (ha i k) (hb k j))]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, (mul_pos_iff.mp hk).resolve_right (fun h => (ha i k).not_gt h.1)⟩
  · rintro ⟨k, h, h'⟩
    exact ⟨k, Finset.mem_univ _, mul_pos h h'⟩

/-- Transport the mixed-product vanishing by cancelling adjacent factors. -/
private theorem shearKill {M N D E F : Matrix ι ι ℚ} [DecidableEq ι] {m : ℕ}
    (hef : E * F = 1) (h : Kill M N m D) :
    Kill (F * M * E) (F * N * E) m (F * D * E) := by
  have step (X Y : Matrix ι ι ℚ) : F * X * E * (F * Y * E) = F * (X * Y) * E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (F * X) E F,
      hef, Matrix.mul_one, Matrix.mul_assoc F X Y]
  induction m generalizing D with
  | zero =>
    rw [Kill] at h ⊢
    rw [h, Matrix.mul_zero, Matrix.zero_mul]
  | succ m ih =>
    rw [Kill] at h ⊢
    rw [step, step]
    exact ⟨ih h.1, ih h.2⟩

variable [DecidableEq ι]

/-- A bound for the reciprocal of the shear parameter, uniform over the
entries. The positivity implication handles zero denominators separately. -/
private theorem subtractionBound {M X : Matrix ι ι ℚ} (hm : NN M) (hx : NN X)
    (hs : ∀ i j, 0 < (X * M) i j → 0 < M i j) :
    ∃ b : ℚ, ∀ d : ℚ, 0 < d → b < d →
      NN ((1 - d⁻¹ • X) * M) ∧ (∀ i j, 0 < ((1 - d⁻¹ • X) * M) i j ↔ 0 < M i j) := by
  let ratio (ij : ι × ι) := (X * M) ij.1 ij.2 / M ij.1 ij.2
  obtain ⟨b, hb⟩ := (Set.finite_range ratio).bddAbove
  refine ⟨b, fun d hd hbd => ?_⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have entry (i j : ι) :
      0 ≤ M i j - d⁻¹ * (X * M) i j ∧
        (0 < M i j - d⁻¹ * (X * M) i j ↔ 0 < M i j) := by
    by_cases h : 0 < M i j
    · have hlt : (X * M) i j / M i j < d :=
        (hb (Set.mem_range_self (f := ratio) (i, j))).trans_lt hbd
      have hp : 0 < M i j - d⁻¹ * (X * M) i j := by
        rw [sub_pos, ← div_eq_inv_mul, div_lt_iff₀ hd, mul_comm]
        exact (div_lt_iff₀ h).mp hlt
      exact ⟨hp.le, iff_of_true hp h⟩
    · have hzero : (X * M) i j = 0 :=
        le_antisymm (not_lt.mp (mt (hs i j) h)) (hx.mul hm i j)
      simp [hzero, hm i j]
  exact ⟨fun i j => (entry i j).1, fun i j => (entry i j).2⟩

/-- Swapping the factors adds exactly the prescribed support. -/
private theorem shearGain {p q : ι → Prop} {M E F : Matrix ι ι ℚ}
    (he : NN E) (hef : E * F = 1)
    (es : ∀ i j, 0 < E i j ↔ i = j ∨ p i ∧ q j)
    (hf : NN (F * M)) (hs : ∀ i j, 0 < (F * M) i j ↔ 0 < M i j) :
    Chain ι M ι (F * M * E) ∧ NN (F * M * E) ∧ Gain p q M (F * M * E) := by
  have chain := Chain.swap E (F * M) he hf
  rw [← Matrix.mul_assoc, hef, Matrix.one_mul] at chain
  refine ⟨chain, hf.mul he, fun i j => ?_⟩
  rw [entryMulPos hf he]
  constructor
  · rintro ⟨k, h, hk⟩
    rcases (es k j).mp hk with rfl | ⟨hp, hq⟩
    · exact Or.inl ((hs i k).mp h)
    · exact Or.inr ⟨hq, k, hp, (hs i k).mp h⟩
  · rintro (h | ⟨hq, k, hp, h⟩)
    · exact ⟨j, (hs i j).mpr h, (es j j).mpr (.inl rfl)⟩
    · exact ⟨k, (hs i k).mpr h, (es k j).mpr (.inr ⟨hp, hq⟩)⟩

/-- One legal shear, performed simultaneously at the two endpoints. -/
theorem shear {M N : Matrix ι ι ℚ} {m : ℕ} (p q : ι → Prop)
    (disj : ∀ i, p i → q i → False) (hm : NN M) (hn : NN N)
    (sm : Safe p q M) (sn : Safe p q N) (kill : Kill M N m (N - M)) :
    ∃ L R : Matrix ι ι ℚ, Chain ι M ι L ∧ Chain ι N ι R ∧ NN L ∧ NN R ∧
      Gain p q M L ∧ Gain p q N R ∧ Kill L R m (R - L) := by
  classical
  let X : Matrix ι ι ℚ := Matrix.of fun i j => if p i ∧ q j then 1 else 0
  have hx : NN X := by
    intro i j
    simp only [X, Matrix.of_apply]
    split <;> simp
  have xs (i j : ι) : 0 < X i j ↔ p i ∧ q j := by
    by_cases h : p i ∧ q j <;> simp [X, h]
  have hxx : X * X = 0 := by
    ext i j
    apply le_antisymm _ (hx.mul hx i j)
    apply not_lt.mp
    intro h
    obtain ⟨k, h1, h2⟩ := (entryMulPos hx hx i j).mp h
    exact disj k ((xs k j).mp h2).1 ((xs i k).mp h1).2
  have support {A : Matrix ι ι ℚ} (ha : NN A) (sa : Safe p q A) (i j : ι)
      (h : 0 < (X * A) i j) : 0 < A i j := by
    obtain ⟨k, h1, h2⟩ := (entryMulPos hx ha i j).mp h
    exact sa i k j ((xs i k).mp h1).1 ((xs i k).mp h1).2 h2
  obtain ⟨b, hb⟩ := subtractionBound hm hx (support hm sm)
  obtain ⟨c, hc⟩ := subtractionBound hn hx (support hn sn)
  obtain ⟨d, hd⟩ := exists_gt (max 0 (max b c))
  rcases max_lt_iff.mp hd with ⟨hd, hbc⟩
  rcases max_lt_iff.mp hbc with ⟨hbd, hcd⟩
  let E := 1 + d⁻¹ • X
  let F := 1 - d⁻¹ • X
  have hpos : 0 < d⁻¹ := inv_pos.mpr hd
  have he : NN E := by
    intro i j
    apply add_nonneg _ (mul_nonneg hpos.le (hx i j))
    rw [Matrix.one_apply]
    split <;> simp
  have es (i j : ι) : 0 < E i j ↔ i = j ∨ p i ∧ q j := by
    change 0 < (1 : Matrix ι ι ℚ) i j + d⁻¹ * X i j ↔ _
    rw [Matrix.one_apply]
    by_cases h : i = j
    · rw [if_pos h]
      exact iff_of_true (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hpos.le (hx i j))) (.inl h)
    · rw [if_neg h, zero_add, mul_pos_iff_of_pos_left hpos, xs, or_iff_right h]
  have hef : E * F = 1 := by
    unfold E F
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hxx, smul_zero, smul_zero, sub_zero, sub_add_cancel]
  obtain ⟨cm, nm, gm⟩ := shearGain he hef es (hb d hd hbd).1 (hb d hd hbd).2
  obtain ⟨cn, nn, gn⟩ := shearGain he hef es (hc d hd hcd).1 (hc d hd hcd).2
  refine ⟨F * M * E, F * N * E, cm, cn, nm, nn, gm, gn, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact shearKill hef kill

end RationalDescent


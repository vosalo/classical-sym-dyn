import Boyle.Finite

/-!
# Clearing denominators along a rational chain

Each factor swap can be made integral after a common scaling of
its two endpoints. Multiplying the scales for consecutive portions
of a path makes their shared endpoint agree exactly. The result is
a statement about multiples of the original matrices.
-/

namespace RationalDescent
open Matrix

/-- An entrywise natural realization of a rational matrix. -/
def Realizes {d e : ℕ} (a : Matrix (Fin d) (Fin e) ℕ)
    (Q : Matrix (Fin d) (Fin e) ℚ) : Prop :=
  ∀ i j, (a i j : ℚ) = Q i j

/-- Strong shift equivalence by factorizations over the natural numbers. -/
inductive Integral : {d e : ℕ} → Matrix (Fin d) (Fin d) ℕ → Matrix (Fin e) (Fin e) ℕ → Prop
  | refl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℕ) : Integral A A
  | swap {d e : ℕ} (T : Matrix (Fin d) (Fin e) ℕ) (S : Matrix (Fin e) (Fin d) ℕ) :
      Integral (T * S) (S * T)
  | trans {d e f : ℕ} {A : Matrix (Fin d) (Fin d) ℕ} {B : Matrix (Fin e) (Fin e) ℕ}
      {C : Matrix (Fin f) (Fin f) ℕ} : Integral A B → Integral B C → Integral A C

variable {d e f : ℕ}

theorem Realizes.unique {U V : Matrix (Fin d) (Fin e) ℕ} {A : Matrix (Fin d) (Fin e) ℚ}
    (hu : Realizes U A) (hv : Realizes V A) : U = V := by
  ext i j
  exact Nat.cast_injective (R := ℚ) ((hu i j).trans (hv i j).symm)

theorem Realizes.mul {U : Matrix (Fin d) (Fin e) ℕ} {V : Matrix (Fin e) (Fin f) ℕ}
    {A : Matrix (Fin d) (Fin e) ℚ} {B : Matrix (Fin e) (Fin f) ℚ}
    (hu : Realizes U A) (hv : Realizes V B) : Realizes (U * V) (A * B) := by
  intro i j
  simp only [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, hu _ _, hv _ _]

/-- A common denominator for all entries of a rectangular factor.
The same construction works for every multiple of that denominator. -/
private theorem clearEntries {A : Matrix (Fin d) (Fin e) ℚ} (ha : NN A) :
    ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ, ∃ U : Matrix (Fin d) (Fin e) ℕ,
      Realizes U (((q * k : ℕ) : ℚ) • A) := by
  let den (ij : Fin d × Fin e) := (A ij.1 ij.2).den
  let q := ∏ ij, den ij
  have hq : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨q, hq, fun k => ?_⟩
  have pick (i : Fin d) (j : Fin e) : ∃ t : ℕ, (t : ℚ) = ((q * k : ℕ) : ℚ) * A i j := by
    have hdiv : (A i j).den ∣ q := Finset.dvd_prod_of_mem den (Finset.mem_univ (i, j))
    obtain ⟨c, hc⟩ := dvd_mul_of_dvd_left hdiv k
    refine ⟨(A i j).num.toNat * c, ?_⟩
    rw [hc, Nat.cast_mul, Nat.cast_mul, ← Int.cast_natCast (A i j).num.toNat,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr (ha i j)), ← Rat.den_mul_eq_num]
    ring
  exact ⟨Matrix.of fun i j => (pick i j).choose, fun i j => (pick i j).choose_spec⟩

private def Clearable (X Y : FinObj) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ,
    ∃ (U : Matrix (Fin X.1) (Fin X.1) ℕ) (V : Matrix (Fin Y.1) (Fin Y.1) ℕ),
      Realizes U (((q * k : ℕ) : ℚ) • X.2) ∧ Realizes V (((q * k : ℕ) : ℚ) • Y.2) ∧
        Integral U V

variable {X Y Z : FinObj}

/-- Scale the two rectangular factors separately. The optional multiplier
k is placed entirely on the first factor, so both products scale by k. -/
private theorem clearSwap (step : Elementary X Y) : Clearable X Y := by
  obtain ⟨T, S, ht, hs, hx, hy⟩ := step
  obtain ⟨a, ha, fa⟩ := clearEntries ht
  obtain ⟨b, hb, fb⟩ := clearEntries hs
  obtain ⟨V, hv⟩ := fb 1
  rw [mul_one] at hv
  refine ⟨a * b, mul_pos ha hb, fun k => ?_⟩
  obtain ⟨U, hu⟩ := fa k
  refine ⟨U * V, V * U, ?_, ?_, .swap U V⟩
  · have h := hu.mul hv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul, mul_right_comm a k b] at h
    rw [hx]
    exact h
  · have h := hv.mul hu
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul, ← mul_assoc, mul_comm b a] at h
    rw [hy]
    exact h

private theorem joinScales (p : Clearable X Y) (r : Clearable Y Z) : Clearable X Z := by
  obtain ⟨a, ha, fa⟩ := p
  obtain ⟨b, hb, fb⟩ := r
  refine ⟨a * b, mul_pos ha hb, fun k => ?_⟩
  obtain ⟨U, V, hu, hv, h₁⟩ := fa (b * k)
  obtain ⟨V', W, hv', hw, h₂⟩ := fb (a * k)
  rw [← mul_assoc] at hu hv
  rw [← mul_assoc, mul_comm b a] at hv' hw
  have he := hv.unique hv'
  subst V'
  exact ⟨U, W, hu, hw, h₁.trans h₂⟩

private theorem clearPath (p : Relation.ReflTransGen Elementary X Y) (ha : NN X.2) :
    Clearable X Y := by
  induction p with
  | refl =>
    obtain ⟨q, hq, f⟩ := clearEntries ha
    refine ⟨q, hq, fun k => ?_⟩
    obtain ⟨U, hu⟩ := f k
    exact ⟨U, U, hu, hu, .refl _⟩
  | tail _ step ih => exact joinScales ih (clearSwap step)

/-- Every nonnegative rational chain admits one positive integer scale
at which all further integer multiples have a natural-number chain. -/
theorem multiple {d e : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} {B : Matrix (Fin e) (Fin e) ℚ}
    (p : Chain (Fin d) A (Fin e) B) (ha : NN A) :
    ∃ q : ℕ, 0 < q ∧ ∀ k : ℕ,
      ∃ (U : Matrix (Fin d) (Fin d) ℕ) (V : Matrix (Fin e) (Fin e) ℕ),
        Realizes U (((q * k : ℕ) : ℚ) • A) ∧ Realizes V (((q * k : ℕ) : ℚ) • B) ∧
          Integral U V :=
  clearPath (chain_iff_finite.mp p) ha

end RationalDescent

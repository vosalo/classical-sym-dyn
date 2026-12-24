import SFTDimension.PerronDivision

/-!
For a polynomial with discrete coefficients, small weighted mass forces
a long zero prefix. The fixed-delay split used in stable commutators
does not require selecting an increasing sequence of delays.

Here r is the reciprocal of β. The discreteness premise is stated
directly as a lower bound, so the estimate also applies in any ordered
coefficient ring with a discrete additive subgroup.
-/
namespace SFTDimension.StableTrackingNorm
open Lean.Grind Semiring Std SeriesInverse IntegralRounding AddCommMonoid AddCommGroup
open PerronDivision (coeff norm pad_norm pad_delay norm_drop norm_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem coeff_bound (r : K) (hr : 0 ≤ r) (p : List K) (i : Nat) :
    r^i * magnitude (coeff p i) ≤ norm r p := by
  induction p generalizing i with
  | nil =>
    simp only [coeff,norm,show magnitude (0:K) = 0 by simp [magnitude]; grind,Semiring.mul_zero]
    exact IsPreorder.le_refl _
  | cons a p ih =>
    cases i with
    | zero =>
      simp only [coeff,pow_zero,one_mul,norm]
      have h := OrderedRing.mul_nonneg hr (norm_nonneg hr p)
      grind
    | succ i =>
      have h := OrderedRing.mul_le_mul_of_nonneg_left (ih i) hr
      have g := mag_nonneg a
      simp only [coeff,norm,pow_succ]
      grind

theorem power_antitone (r : K) (hr : 0 ≤ r) (h1 : r ≤ 1) {i j : Nat} (h : i ≤ j) :
    r^j ≤ r^i := by
  induction h with
  | refl => exact IsPreorder.le_refl _
  | @step n _ ih =>
    rw [pow_succ]
    have h := OrderedRing.mul_le_mul_of_nonneg_left h1 (power_nonneg hr n)
    rw [mul_one] at h
    exact IsPreorder.le_trans _ _ _ h ih

theorem discrete_delay (r : K) (hr : 0 ≤ r) (h1 : r ≤ 1) (p : List K)
    (discrete : ∀ i, coeff p i ≠ 0 → 1 ≤ magnitude (coeff p i))
    (n : Nat) (small : norm r p < r^n) : ∀ i < n, coeff p i = 0 := by
  intro i hi
  by_cases hn : coeff p i = 0
  · exact hn
  exfalso
  have b := coeff_bound r hr p i
  have le := power_antitone r hr h1 (Nat.le_of_lt hi)
  have e := OrderedRing.mul_le_mul_of_nonneg_left (discrete i hn) (power_nonneg hr i)
  rw [mul_one] at e
  grind

/-- Removal of the fixed j-degree prefix gives another j-delayed
polynomial. The scaled norm identity is exact. -/
theorem fixed_split (r : K) (hr : 0 ≤ r) (h1 : r ≤ 1) (p : List K)
    (discrete : ∀ i, coeff p i ≠ 0 → 1 ≤ magnitude (coeff p i))
    (j : Nat) (small : norm r p < r^(j+j)) :
    (∀ i < j, coeff (p.drop j) i = 0) ∧
    norm r p = r^j * norm r (p.drop j) := by
  have h := discrete_delay r hr h1 p discrete (j+j) small
  refine ⟨?_,norm_drop r p j (fun i hi => h i (by omega))⟩
  have eq (n i : Nat) (p : List K) : coeff (p.drop n) i = coeff p (n+i) := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      cases p with
      | nil => cases i <;> rfl
      | cons a p =>
        rw [List.drop_succ_cons,ih]
        rw [Nat.succ_add]
        rfl
  intro i hi
  rw [eq]
  exact h _ (by omega)

/-- In particular, the smallness estimate may be prescribed in
advance, even for an arbitrary (unbounded-degree) sequence. -/
theorem fixed_split_bound (r : K) (hr : 0 < r) (h1 : r ≤ 1) (p : List K)
    (discrete : ∀ i, coeff p i ≠ 0 → 1 ≤ magnitude (coeff p i))
    (j : Nat) (δ : K) (small : norm r p < r^(j+j))
    (s : norm r p ≤ r^j * δ) :
    (∀ i < j, coeff (p.drop j) i = 0) ∧ norm r (p.drop j) ≤ δ := by
  obtain ⟨late,e⟩ := fixed_split r (by grind) h1 p discrete j small
  refine ⟨late,?_⟩
  have pos (k : Nat) : 0 < r^k := by
    induction k with
    | zero => simp [pow_zero]; grind
    | succ j ih => rw [pow_succ]; exact OrderedRing.mul_pos ih hr
  have hp := pos j
  rw [e] at s
  by_cases hn : norm r (p.drop j) ≤ δ
  · exact hn
  exfalso
  have h : δ < norm r (p.drop j) := by grind
  have v := OrderedRing.mul_pos hp (show 0 < norm r (p.drop j)-δ by grind)
  grind

/-- Actual integral coefficients satisfy the discreteness premise. -/
theorem integral_discrete (p : List K) (h : Integral (coeff p)) :
    ∀ i, coeff p i ≠ 0 → 1 ≤ magnitude (coeff p i) := by
  intro i hi
  obtain ⟨z,hz⟩ := h i
  have nz : z ≠ 0 := by
    intro e
    apply hi
    rw [hz,e,Ring.intCast_zero]
  have pos (z : Int) (hp : 0 < z) : 1 ≤ (z:K) := by
    have e := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (z-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at e
    grind
  by_cases hp : 0 < z
  · have e := pos z hp
    have nn : 0 ≤ (z:K) := by grind
    rw [hz,magnitude,if_pos nn]
    exact e
  · have e := pos (-z) (by omega)
    rw [Ring.intCast_neg] at e
    have nn : ¬ 0 ≤ (z:K) := by grind
    rw [hz,magnitude,if_neg nn]
    exact e

theorem integral_fixed_split_bound (r : K) (hr : 0 < r) (h1 : r ≤ 1) (p : List K)
    (integral : Integral (coeff p)) (j : Nat) (δ : K)
    (small : norm r p < r^(j+j)) (s : norm r p ≤ r^j * δ) :
    (∀ i < j, coeff (p.drop j) i = 0) ∧ norm r (p.drop j) ≤ δ :=
  fixed_split_bound r hr h1 p (integral_discrete p integral) j δ small s

end SFTDimension.StableTrackingNorm

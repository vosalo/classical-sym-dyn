import SFTDimension.RankFreeCapRounding

/-! Individual discounted entry caps, in addition to the cap sum.
These retain the per-source budget required by shifted reserves. -/
namespace SFTDimension.RankFreeDiscountNorm
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open RankFreeEntryDet RankFreeCapNorm RankFreeReferenceAdjugate
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d : Nat} {r b γ : K} {w : Fin d→Nat}
set_option linter.unusedSectionVars false

def Discount (r γ : K) (w : Fin d→Nat) (E : M K d) : Prop :=
  ∀ n i j,mass r (E i j) n≤γ*r^(w j)

theorem Discount.neg {E : M K d} (h : Discount r γ w E) : Discount r γ w (neg E) := by
  intro n i j; unfold AnalyticMatrix.neg; rw [RankFreeEntryDet.mass_neg]; exact h n i j

theorem Discount.mono {E : M K d} {γ' : K} (hr : 0≤r) (h : Discount r γ w E) (le : γ≤γ') :
    Discount r γ' w E := fun n i j=>IsPreorder.le_trans _ _ _ (h n i j)
      (OrderedRing.mul_le_mul_of_nonneg_right le (power_nonneg hr _))

theorem Discount.add {E F : M K d} {γ' : K} (hr : 0≤r)
    (h : Discount r γ w E) (g : Discount r γ' w F) : Discount r (γ+γ') w (add E F) := by
  intro n i j
  have t := mass_add hr (E i j) (F i j) n
  apply IsPreorder.le_trans _ _ _ t
  have a := h n i j
  have b := g n i j
  grind

theorem Discount.left_mul {E F : M K d} (hr : 0≤r) (gp : 0≤γ)
    (h : NormBound r b E) (g : Discount r γ w F) : Discount r (b*γ) w (compose E F) := by
  intro n i j
  have t := left_entry_cap hr E F h (fun j=>γ*r^(w j))
    (fun j=>OrderedRing.mul_nonneg gp (power_nonneg hr _)) g n i j
  grind

theorem Discount.inverse {E : M K d} (hr : 0≤r) (gp : 0≤γ)
    (h : CapBound r b E) (g : Discount r γ w E) (small : b+b≤1)
    (late : AnalyticMatrix.Delayed 1 E) :
    Discount r (γ+γ) w (sub (seriesSum E) I) := by
  have norm := sum_norm hr h.nonneg small h.norm late
  have eq : sub (seriesSum E) I=compose (seriesSum E) E := by
    have t := seriesSum_right late
    rw [mul_sub_right,right_id] at t
    funext i j n
    have e := congrArg (fun M=>M i j n) t
    unfold sub AnalyticMatrix.add AnalyticMatrix.neg at *
    grind
  rw [eq]
  have z := g.left_mul hr gp norm
  change Discount r (2*γ) w (compose (seriesSum E) E) at z
  exact z.mono hr (by grind)

theorem product_discount {E F : M K d} {γ' : K} (hr : 0≤r) (gp' : 0≤γ')
    (h : Discount r γ w (sub E I)) (g : Discount r γ' w (sub F I))
    (bnd : NormBound r b (sub E I)) :
    Discount r (γ+γ'+b*γ') w (sub (compose E F) I) := by
  rw [diff_product]
  exact (h.add hr g).add hr (g.left_mul hr gp' bnd)

/-- A zero-weight correction coordinate ensures determinant
normalization preserves an individual discounted entry cap. -/
theorem corrected_discount {w : Fin (d+1)→Nat} (w0 : w 0=0) {E : M K (d+1)}
    {a : Nat} {T : K} (a0 : 0<a) (h : AnalyticMatrix.Delayed a E)
    (hr : 0≤r) (gp : 0≤γ) (tp : 0≤T) (dt : T+T≤1)
    (g : Discount r γ w E) (db : ∀ n,mass r (deviation E) n≤T) :
    Discount r ((1+(T+T))*γ+(T+T)) w (correct E) := by
  intro n i j
  have u := SeriesInverse.uniform hr dt db n
  have u0 := deviation_delay h 0 a0
  unfold correct
  by_cases q : j=0
  · subst j
    rw [if_pos rfl,w0,pow_zero,mul_one]
    have e := column_bound hr (decide (i=0)) u0 (E i 0) n
    have z := OrderedRing.mul_le_mul_of_nonneg_right u (mass_nonneg hr (E i 0) n)
    have h := g n i 0
    rw [w0,pow_zero,mul_one] at h
    have t := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤1+(T+T) by grind)
    apply IsPreorder.le_trans _ _ _ e
    grind
  · rw [if_neg q]
    have h := g n i j
    have z := OrderedRing.mul_nonneg (show 0≤(T+T)*γ+(T+T) by
      have := OrderedRing.mul_nonneg (show 0≤T+T by grind) gp
      grind) (power_nonneg hr (w j))
    grind

theorem Discount.entryCaps {E : M K d} (hr : 0≤r) (gp : 0≤γ) (h : Discount r γ w E) :
    EntryCaps r (fun j=>γ*r^(w j)) E :=
  ⟨fun _=>OrderedRing.mul_nonneg gp (power_nonneg hr _),h⟩

/-- The aggregate and discounted bounds admit a simultaneous choice
of column caps, by taking the lesser of the two bounds in each column. -/
theorem simultaneous_caps {E : M K d} (hr : 0≤r) (gp : 0≤γ)
    (h : CapBound r b E) (g : Discount r γ w E) :
    ∃ c : Fin d→K, EntryCaps r c E ∧ sum d c≤b ∧ ∀j,c j≤γ*r^(w j) := by
  obtain ⟨u,hu,ut⟩ := h
  let c := fun j=>if u j≤γ*r^(w j) then u j else γ*r^(w j)
  have cu (j : Fin d) : c j≤u j := by
    unfold c
    split <;> grind
  have cg (j : Fin d) : c j≤γ*r^(w j) := by
    unfold c
    split <;> grind
  have cn (j : Fin d) : 0≤c j := by
    have := hu.1 j
    have := OrderedRing.mul_nonneg gp (power_nonneg hr (w j))
    unfold c
    split <;> grind
  refine ⟨c,⟨cn,?_⟩,IsPreorder.le_trans _ _ _ (sum_mono cu) ut,cg⟩
  intro n i j
  have a := hu.2 n i j
  have b := g n i j
  unfold c
  split <;> grind

#print axioms simultaneous_caps
#print axioms Discount.left_mul
#print axioms Discount.inverse
#print axioms corrected_discount
end SFTDimension.RankFreeDiscountNorm

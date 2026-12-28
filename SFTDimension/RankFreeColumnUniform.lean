import SFTDimension.RankFreeColumnPerturbation

/-! Turn the column-product estimate into a genuine bound uniform in
rank. The elementary majorant 2^m for m>2S avoids exponential
functions or completed series fields. -/
namespace SFTDimension.RankFreeColumnBounds
set_option linter.unusedSectionVars false
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant SeriesAdjugate AnalyticMatrix
open RankFreeColumnAlgebra
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem listMass_nonneg {I : Type} (f : I→K) (l : List I) (h : ∀ i∈l,0≤f i) :
    0≤listMass f l := by
  induction l with
  | nil => exact IsPreorder.le_refl _
  | cons a l ih =>
    rw [listMass]
    have ha := h a (by simp)
    have hl := ih (fun i mi=>h i (by simp [mi]))
    grind

theorem product_one_add_nonneg {I : Type} (f : I→K) (l : List I) (h : ∀ i∈l,0≤f i) :
    0≤product (fun i=>1+f i) l :=
  product_nonneg l (fun i mi=>by have := h i mi; have := OrderedRing.zero_le_one (R:=K); grind)

theorem product_times_complement {I : Type} (f : I→K) (l : List I)
    (h : ∀ i∈l,0≤f i) :
    product (fun i=>1+f i) l*(1-listMass f l)≤1 := by
  induction l with
  | nil => simp [product,listMass]; grind
  | cons a l ih =>
    have ha := h a (by simp)
    have hl (i : I) (mi : i∈l) := h i (by simp [mi])
    have sl := listMass_nonneg f l hl
    have pl := product_one_add_nonneg f l hl
    have z : (1+f a)*(1-(f a+listMass f l))≤1-listMass f l := by
      have z1 := OrderedRing.mul_nonneg ha ha
      have z2 := OrderedRing.mul_nonneg ha sl
      grind
    rw [listMass,product,CommSemiring.mul_comm (1+f a),mul_assoc]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left z pl) (ih hl)

theorem product_small_total {I : Type} (f : I→K) (l : List I)
    (h : ∀ i∈l,0≤f i) (small : listMass f l+listMass f l≤1) :
    product (fun i=>1+f i) l≤1+1 := by
  have p := product_one_add_nonneg f l h
  have t := product_times_complement f l h
  have u := OrderedRing.mul_le_mul_of_nonneg_left small p
  grind

theorem listMass_scale {I : Type} (f : I→K) (l : List I) (s : K) :
    listMass (fun i=>f i*s) l=listMass f l*s := by
  induction l with
  | nil => simp [listMass,zero_mul]
  | cons a l ih => rw [listMass,ih,listMass,right_distrib]

theorem product_power {I : Type} (f : I→K) (l : List I) (m : Nat) :
    product (fun i=>f i^m) l=(product f l)^m := by
  induction l with
  | nil => rw [product,product,one_pow]
  | cons a l ih => rw [product,ih,product,CommSemiring.mul_pow]

theorem pow_mono_nonneg {x y : K} (hx : 0≤x) (hxy : x≤y) (m : Nat) :
    x^m≤y^m := by
  have hy := IsPreorder.le_trans _ _ _ hx hxy
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact IsPreorder.le_refl _
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right ih hx)
      (OrderedRing.mul_le_mul_of_nonneg_left hxy (power_nonneg hy m))

theorem bernoulli {x : K} (hx : 0≤x) (m : Nat) :
    1+(m:K)*x≤(1+x)^m := by
  have p : 0≤1+x := by have := OrderedRing.zero_le_one (R:=K); grind
  induction m with
  | zero => simp [pow_zero,natCast_zero,zero_mul,add_zero]; exact IsPreorder.le_refl _
  | succ m ih =>
    have k := OrderedRing.mul_le_mul_of_nonneg_right ih p
    have z : 1+((m+1:Nat):K)*x≤(1+(m:K)*x)*(1+x) := by
      rw [natCast_succ]
      have h := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R:=K) (a:=m)) hx) hx
      grind
    rw [pow_succ]
    exact IsPreorder.le_trans _ _ _ z k

section Field
variable {U : Type} [Field U] [LE U] [LT U] [IsLinearOrder U]
  [LawfulOrderLT U] [OrderedRing U] [DecidableLE U]

/-- One scalar constant for all ranks, controlled solely by the
sum of the nonnegative column errors (no completeness needed). -/
theorem rank_free_product (arch : Arch U) (B : U) (bp : 0≤B) :
    ∃ C : U, 1≤C ∧ ∀ (I : Type) (f : I→U) (L : List I),
      (∀ j∈L, 0≤f j) → listMass f L≤B →
      product (fun j=>1+f j) L≤C := by
  obtain ⟨m,hm⟩ := arch.unbounded (1:U) OrderedRing.zero_lt_one (B+B)
  rw [mul_one] at hm
  have mp : 0<(m:U) := by grind
  have mn : (m:U)≠0 := by grind
  have ip := Field.IsOrdered.inv_pos_iff.mpr mp
  have i0 : 0≤((m:U)⁻¹) := by grind
  refine ⟨(1+1:U)^m,?_,?_⟩
  · have h : (0:U)≤1 := OrderedRing.zero_le_one
    have e : (1:U)≤1+1 := by grind
    have t := pow_mono_nonneg h e m
    simpa only [one_pow] using t
  · intro I f L fn bound
    let g (j : I) := f j*(m:U)⁻¹
    have gn (j : I) (mj : j∈L) : 0≤g j := OrderedRing.mul_nonneg (fn j mj) i0
    have b : listMass g L+listMass g L≤1 := by
      unfold g
      rw [listMass_scale,←right_distrib]
      have h : listMass f L+listMass f L≤(m:U) := by grind
      have z := OrderedRing.mul_le_mul_of_nonneg_right h i0
      rwa [Field.mul_inv_cancel mn] at z
    have h := product_small_total g L gn b
    have t : product (fun j=>1+f j) L≤product (fun j=>(1+g j)^m) L := by
      apply product_mono
      · intro j mj; have := fn j mj; have := OrderedRing.zero_le_one (R:=U); grind
      · intro j mj
        have z := bernoulli (gn j mj) m
        have eq : (m:U)*g j=f j := by unfold g; rw [CommSemiring.mul_comm (f j),←mul_assoc,Field.mul_inv_cancel mn,one_mul]
        rwa [eq] at z
    rw [product_power] at t
    exact IsPreorder.le_trans _ _ _ t (pow_mono_nonneg (product_one_add_nonneg g L gn) h m)

end Field

#print axioms rank_free_product
end SFTDimension.RankFreeColumnBounds

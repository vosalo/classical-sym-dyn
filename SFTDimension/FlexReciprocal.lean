import SFTDimension.FlexIntegral

/-! The reciprocal map on [1,∞) is nonexpansive. A positive integer
cutoff keeps every branch in this interval, including at ties. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open IntegralRounding (magnitude)
open SeriesInverse (mag_nonneg mag_add mag_mul mag_neg)
variable {m : Nat}

def rate (g h : Gauge m) (b : Nat) (t : Rat) (x : VecQ m) :=
  (max (b:Rat) (mix t (g.len x) (h.len x)))⁻¹

theorem inv_antitone {x y : Rat} (px : 0<x) (h : x≤y) : y⁻¹ ≤ x⁻¹ := by
  have py : 0<y := by grind
  apply Rat.le_of_mul_le_mul_left _ px
  have u := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr py))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt py)] at u
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt px)]

private theorem inverse_difference {x y : Rat} (hx : 1≤x) (hy : 1≤y) :
    magnitude (x⁻¹-y⁻¹) ≤ magnitude (x-y) := by
  have px : 0<x := by grind
  have py : 0<y := by grind
  have one : (1:Rat)⁻¹=1 := by simpa only [Rat.one_mul] using Rat.mul_inv_cancel 1 (by decide)
  have ix : x⁻¹≤1 := by simpa only [one] using inv_antitone (by decide : (0:Rat)<1) hx
  have iy : y⁻¹≤1 := by simpa only [one] using inv_antitone (by decide : (0:Rat)<1) hy
  have jx := Rat.le_of_lt (Rat.inv_pos.mpr px)
  have jy := Rat.le_of_lt (Rat.inv_pos.mpr py)
  have eq : x⁻¹-y⁻¹= -(x-y)*x⁻¹*y⁻¹ := by
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt px)
    have := Rat.mul_inv_cancel _ (Rat.ne_of_gt py)
    grind
  rw [eq,mag_mul,mag_mul,mag_neg,show magnitude x⁻¹=x⁻¹ from if_pos jx,
    show magnitude y⁻¹=y⁻¹ from if_pos jy]
  have e := Rat.mul_le_mul_of_nonneg_left ix (mag_nonneg (x-y))
  have f := Rat.mul_le_mul_of_nonneg_left iy (Rat.mul_nonneg (mag_nonneg (x-y)) jx)
  rw [Rat.mul_one] at e f
  exact Rat.le_trans f e

theorem ScalarLip.inv_one {f : Rat→Rat} (h : ScalarLip f)
    (pos : ∀ t, 0≤t → t≤1 → 1≤f t) : ScalarLip (fun t=>(f t)⁻¹) := by
  obtain ⟨B,hB,e⟩ := h
  refine ⟨B,hB,fun s t sl sh tl th=>?_⟩
  exact Rat.le_trans (inverse_difference (pos t tl th) (pos s sl sh)) (e s t sl sh tl th)

theorem mix_lip (a b : Rat) : ScalarLip (fun t=>mix t a b) := by
  refine ⟨magnitude (b-a)+1,by have := mag_nonneg (b-a); grind,?_⟩
  intro s t _ _ _ _
  rw [show mix t a b-mix s a b=(t-s)*(b-a) by unfold mix; grind,mag_mul]
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (mag_nonneg _)

theorem rate_lip (g h : Gauge m) (b : Nat) (pb : 0<b) :
    ∀ x, ∃ B : Rat, 0<B ∧ ∀ s t : Rat, 0≤s→s≤1→0≤t→t≤1→
    magnitude (rate g h b t x-rate g h b s x) ≤ magnitude (t-s)*B := by
  intro x
  apply ScalarLip.inv_one ((ScalarLip.const (b:Rat)).cup (mix_lip (g.len x) (h.len x)))
  intro t _ _
  have hx : (1:Rat) ≤ b := Rat.natCast_le_natCast.mpr (show 1≤b from pb)
  have e (x y : Rat) : max x y = if x≤y then y else x := by rfl
  rw [e]; split <;> grind

#print axioms rate_lip
end SFTDimension.ClockTrace.Flex.Frame

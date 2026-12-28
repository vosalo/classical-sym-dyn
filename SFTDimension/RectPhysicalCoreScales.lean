import SFTDimension.RectPhysicalCoreComparison
import SFTDimension.ScaleFeasibility
import SFTDimension.CoreComparisonResidual

/-! Simultaneous low route perturbation and tail tolerances are chosen
before the variable high-precision cutoff. -/
namespace SFTDimension.HubChart
open ProtectedHub
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
open CoreComparisonBounds
attribute [local instance] Semiring.natCast Ring.intCast

private theorem pow_base_mono {x y : Rat} (x0 : 0≤x) (xy : x≤y) (n : Nat) : x^n≤y^n := by
  have y0 := Rat.le_trans x0 xy
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih x0)
      (Rat.mul_le_mul_of_nonneg_left xy (power_nonneg y0 n))

/-- The factor-mass budget and true-tail tolerance are independent of
all spectator dimensions, coefficients and late supply thresholds. -/
theorem core_budget_exists {B : Rat} (B1 : 1≤B) (m : Nat) :
    ∃ u b : Rat, 0<u ∧ 0<b ∧
      rad (coreDelta B u) (4*m)*B + ((1+coreDelta B u)^(4*m)*b+b)≤1 := by
  let q : Rat := 2^(4*m)
  have q1 : 1≤q := by
    change (1:Rat)≤(2:Rat)^(4*m)
    simpa [one_pow] using pow_base_mono (x:=1) (y:=2) (by grind) (by grind) (4*m)
  have B0 : 0≤B := by grind
  have qp : 0≤q := by grind
  let C := (1+B)*(1+B)
  have C1 : 1≤C := by
    have hl := Rat.mul_le_mul_of_nonneg_left (show 1≤1+B by grind) (show 0≤1+B by grind)
    unfold C; grind
  have C0 : 0≤C := by grind
  let D := 1 + 2*q*B
  have D1 : 1≤D := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤2 by grind) qp) B0
    unfold D; grind
  have DC : 1≤D*C := by
    have hh := Rat.mul_le_mul_of_nonneg_right D1 C0
    rw [one_mul] at hh
    exact Rat.le_trans C1 hh
  obtain ⟨u,up,ub⟩ := rationalArch.small 1 (by grind : (0:Rat)<1) (D*C) (by grind)
  obtain ⟨b,bp,bb⟩ := rationalArch.small ((1:Rat)/2) (by grind : (0:Rat)<1/2) (q+1) (by grind)
  let δ := coreDelta B u
  have δeq : δ=C*u := rfl
  have δ0 : 0≤δ := by rw [δeq]; exact Rat.mul_nonneg C0 (Rat.le_of_lt up)
  have δD : D*δ≤1 := by rw [δeq,←mul_assoc]; exact ub
  have δ1 : δ≤1 := by
    have e := Rat.mul_le_mul_of_nonneg_right D1 δ0
    rw [one_mul] at e
    exact Rat.le_trans e δD
  have low := AnalyticMatrix.rad_linear δ0 δ1 (4*m)
  have l := Rat.mul_le_mul_of_nonneg_right low B0
  change rad δ (4*m)*B≤(q-1)*δ*B at l
  have nbd : q*B*δ≤(1:Rat)/2 := by
    have DD : D*δ=δ+2*(q*B*δ) := by unfold D; grind
    rw [DD] at δD
    grind
  have ll : rad δ (4*m)*B≤(1:Rat)/2 := by
    have e := Rat.mul_nonneg δ0 B0
    grind
  have pe : (1+δ)^(4*m)≤q := by exact pow_base_mono (by grind) (by grind) _
  have mt := Rat.mul_le_mul_of_nonneg_right pe (Rat.le_of_lt bp)
  have rr : (1+δ)^(4*m)*b+b≤(1:Rat)/2 := by grind
  exact ⟨u,b,up,bp,by grind⟩

/-- Choose the low onset h above the fixed-board reserve threshold,
with the common-hub precision scale subsequently chosen >=2h. -/
theorem core_scales_exists {B r : Rat} (B1 : 1≤B) (rp : 0<r) (r1 : r<1)
    (m h₀ : Nat) :
    ∃ u b : Rat, ∃ h : Nat, 0<u ∧ 0<b ∧ h₀≤h ∧ r^h≤u ∧ 0<r^h*u ∧
      rad (coreDelta B u) (4*m)*B+((1+coreDelta B u)^(4*m)*b+b)≤1 := by
  obtain ⟨u,b,up,bp,budget⟩ := core_budget_exists B1 m
  obtain ⟨h,hh,le⟩ := AnalyticMatrix.geometric_small rp r1 up h₀
  exact ⟨u,b,h,up,bp,hh,le,Rat.mul_pos (AnalyticMatrix.geometric_positive rp _) up,budget⟩

local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

namespace ProtectedHub
variable {d N : Nat} {L : CopyLayout d} {T : Twins L} {V : M Int d}
  (H : ProtectedHub L T V)

/-- Coarse-model agreement through N is physical-model agreement through N,
with no extra loss of delay from the actual supplier frame. -/
theorem core_tail_delay {F : M Int d} (e : Prefix N (I -ₘ L.coarse V) F) :
    SeriesDeterminant.Delayed N (H.physical -ₘ H.frame F) := by
  rw [←H.frame_start,frame,frame,←mul_sub_left,←mul_sub_right]
  exact delayed_comp_left (delayed_comp_right
    (fun i j n hn=>by unfold sub add neg; have t := e i j n hn; simp [sub,add,neg] at t; omega) H.Pleft) H.PrightInv

/-- If the high-radius physical chart residual is uniformly bounded then
a fixed low-radius tail tolerance is available at all sufficiently high
cutoffs, even when the physical dimension varies with N. -/
theorem core_tail_mass {F : M Int d} {r s η M b : Rat}
    (hr : r=η*s) (η0 : 0≤η) (η1 : η≤1) (s0 : 0≤s)
    (e : Prefix N (I -ₘ L.coarse V) F)
    (bound : NormBound s M (castMatrix (K:=Rat) (H.physical -ₘ H.frame F)))
    (t : η^N*M≤b) :
    NormBound r b (castMatrix (K:=Rat) (H.physical -ₘ H.frame F)) := by
  have late := H.core_tail_delay e
  rw [hr]
  exact norm_mono (delayed_shrink η0 η1 s0 (fun i j n hn=>by
    simp [castMatrix,castLabel,late i j n hn,Ring.intCast_zero]) bound) t

end ProtectedHub

end SFTDimension.HubChart

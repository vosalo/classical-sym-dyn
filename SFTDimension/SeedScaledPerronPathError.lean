import SFTDimension.SeedScaledPerronAlignment

/-! Simultaneous two-sided presentation errors in the discounted norm.
The signed comparison and its inverse are measured against the actual
reference, not the matrix rank. -/
namespace SFTDimension.SeedScaledPerron
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PolynomialEval StableFactorInverse PerronPathLift PerronInitialPath PerronAppend
open PerronPathJoin PerronRootLift AnalyticStableTrack AnalyticJointError
open PerronHomotopy PerronLift SeriesAdjugate PerronComparisonPath
open WeightedPerronLift WeightedHomotopyShears WeightedPerronHomotopy WeightedPerronComparison
open RankFreeWeightedRounding WeightFilteredAlgebra AsymmetricGridRounding WeightedPerronPaths
open RankFreeCapNorm RankFreeDiscountNorm
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem presentation_deviation (F : M K d) (x y : Unit K d r) :
    sub (presentation F x y) F =
      add (add (compose (sub x.f I) F) (compose F (sub y.g I)))
          (compose (sub x.f I) (compose F (sub y.g I))) := by
  unfold presentation
  simp only [mul_sub_left,mul_sub_right,left_id,right_id]
  funext i j n; simp only [add,sub,neg]; grind

theorem presentation_discount_error {w : Fin d→Nat}
    {F : M K d} {x y : Unit K d r} {b δ : K}
    (bp : 0≤b) (dp : 0≤δ)
    (fn : NormBound r.val b F)
    (fw : RightWeightBound r.val b (fun j=>r.val^w j) F)
    (xn : NormBound r.val δ (sub x.f I))
    (xc : Discount r.val δ w (sub x.f I))
    (yc : Discount r.val δ w (sub y.g I)) :
    Discount r.val ((δ+δ+δ*δ)*b) w (sub (presentation F x y) F) := by
  rw [presentation_deviation]
  have u := right_discount (r:=r) bp dp xc fw
  have v := yc.left_mul r.property dp fn
  have z := v.left_mul r.property (OrderedRing.mul_nonneg bp dp) xn
  have t := (u.add r.property v).add r.property z
  exact t.mono r.property (by grind)

theorem presentation_weighted_error {w : Fin d→Nat} {F X : M K d}
    {x y : Unit K d r} (xf : WA w X)
    (late : WM (fun _=>0) w h (sub X F))
    (xlate : WM (fun _=>0) w h (sub x.f I))
    (ylate : WM (fun _=>0) w h (sub y.g I)) :
    WM (fun _=>0) w h (sub (presentation X x y) F) := by
  have eq : sub (presentation X x y) F=
      add (sub (presentation X x y) X) (sub X F) := by
    funext i j n; simp only [sub,add,neg]; grind
  rw [eq,presentation_deviation]
  exact (((weighted_right xlate xf).add (weighted_left _ _ ylate)).add
    (weighted_left _ _ (weighted_left _ _ ylate))).add late

theorem append_discount {w : Fin d→Nat} {A B : M K d} {e : K}
    (ep : 0≤e) (k : Nat) (p : Discount r.val e w (sub A B)) :
    Discount r.val e (appendWeights w k) (sub (appendSlot A) (appendSlot B)) := by
  intro n i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · have eq : sub (appendSlot A) (appendSlot B) (Fin.last d) (Fin.last d)=fun _=>0 := by
      funext n; unfold sub add neg; rw [appendSlot_ll,appendSlot_ll]; grind
    rw [eq,SeriesDeterminant.mass_zero]
    exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)
  · rename_i j
    have eq : sub (appendSlot A) (appendSlot B) (Fin.last d) j.castSucc=fun _=>0 := by
      funext n; unfold sub add neg; rw [appendSlot_lc,appendSlot_lc]; grind
    rw [eq,SeriesDeterminant.mass_zero]
    exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)
  · rename_i i
    have eq : sub (appendSlot A) (appendSlot B) i.castSucc (Fin.last d)=fun _=>0 := by
      funext n; unfold sub add neg; rw [appendSlot_cl,appendSlot_cl]; grind
    rw [eq,SeriesDeterminant.mass_zero]
    exact OrderedRing.mul_nonneg ep (power_nonneg r.property _)
  · rename_i i j
    have eq : sub (appendSlot A) (appendSlot B) i.castSucc j.castSucc=sub A B i j := by
      funext n; unfold sub add neg; rw [appendSlot_cc,appendSlot_cc]
    rw [eq]
    simpa [appendWeights] using p n i j

#print axioms presentation_discount_error
#print axioms presentation_weighted_error
end SFTDimension.SeedScaledPerron

import SFTDimension.PaidSupplierPair

/-! Uniform numerical bounds may be selected before requesting
arbitrarily small positive error tolerances from the extracted
pair. No circular dependence of the chart envelope on those errors. -/
namespace SFTDimension.PrepaidPorts.Board
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (power_nonneg)
open RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem paidNormBudget_uniform (m : Nat) (r M S x a b e y : K)
    (Sp : 0≤S) (ap : a≤1) (bp : b≤1) (ep : e≤1) (yp : y≤1) :
    paidNormBudget m r M S x a b e y≤paidNormBudget m r M S x 1 1 1 1 := by
  have inv : 0≤paidInventory m S := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
  have one : (0:K)≤1:=OrderedRing.zero_le_one
  have b1 : oldNormBudget r M x a b e≤oldNormBudget r M x 1 1 1 := by unfold oldNormBudget; grind
  have c1 : oldWeightBudget r M S a b e y≤oldWeightBudget r M S 1 1 1 1 := by
    unfold oldWeightBudget
    have q:=OrderedRing.mul_le_mul_of_nonneg_right (show (1+e)+M≤(1+1)+M by grind) Sp
    grind
  unfold paidNormBudget
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (show (0:K)≤1+1 by grind)
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (show 0≤1+paidInventory m S by grind)
  grind

theorem supplierChartBudget_nonneg (m : Nat) (M S : K) (mp : 0≤M) (Sp : 0≤S) :
    0≤supplierChartBudget m M S := by
  unfold supplierChartBudget supplierInventory paidInventory
  dsimp only
  have one : (0:K)≤1:=OrderedRing.zero_le_one
  have seven : (0:K)≤((7:Nat):K):=OrderedRing.natCast_nonneg
  have nine : (0:K)≤((9:Nat):K):=OrderedRing.natCast_nonneg
  have p := OrderedRing.mul_nonneg (show (0:K)≤((m+1:Nat):K) from OrderedRing.natCast_nonneg) Sp
  have z : 0≤1+(M+1+((7:Nat):K)) := by grind
  have C := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg z z) (OrderedRing.mul_nonneg z z)
  have last := OrderedRing.mul_nonneg (show 0≤1+_ by grind : 0≤1+((1+(M+1+((7:Nat):K)))*(1+(M+1+((7:Nat):K))))*((1+(M+1+((7:Nat):K)))*(1+(M+1+((7:Nat):K))))) (show 0≤_ by grind : 0≤((m+1:Nat):K)*S+((9:Nat):K))
  grind

theorem supplierFrameBudget_uniform (m : Nat) (r M S x a b e y : K)
    (mp : 0≤M) (Sp : 0≤S) (ap : a≤1) (bp : b≤1) (ep : e≤1) (yp : y≤1) :
    supplierChartBudget m M S * paidNormBudget m r M S x a b e y * supplierChartBudget m M S
    ≤ supplierChartBudget m M S * paidNormBudget m r M S x 1 1 1 1 * supplierChartBudget m M S := by
  have NN := supplierChartBudget_nonneg m M S mp Sp
  exact OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_left (paidNormBudget_uniform m r M S x a b e y Sp ap bp ep yp) NN) NN

#print axioms paidNormBudget_uniform
#print axioms supplierFrameBudget_uniform
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.HubChart.ProtectedHub
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (power_nonneg)
open RankFreeCapNorm
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {L : CopyLayout d} {T : Twins L} {V : M Int d} {H : ProtectedHub L T V}
variable {w : Fin d→Nat} {r b c c' : K} {F : M Int d}
theorem ScaledFrame.mono_norm (data : H.ScaledFrame w r b c F)
    (rp : 0≤r) (le : c≤c') : H.ScaledFrame w r b c' F :=
  ⟨data.chart,data.hub,data.new,data.marks,data.filter,norm_mono data.norm le,
   data.weight.mono_generic (fun _=>power_nonneg rp _) le⟩
#print axioms ScaledFrame.mono_norm
end SFTDimension.HubChart.ProtectedHub

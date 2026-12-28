import SFTDimension.PreparedHighReadout
import SFTDimension.StableChartComparison

/-! Exact high comparisons of actual prepared pairs have their low
stable acceptance obstruction read by the intrinsic signed character,
without ordinary fixed-rank polynomial elementarity. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open StabilizedPaidShape StableComparisonClosure AsymmetricGridRounding WeightedPresentation
open Signed.Countdown Signed.Countdown.ComparisonPadding
open MergeRouteAction Periodic PeriodicAction
open Signed.Countdown.IsoRelative
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
variable {P : PreparedPair A B} {T : Skeleton P K} {v : T.PhaseChoice}
namespace Skeleton.Candidate
variable (J : T.Candidate v)

theorem twice_large : 3≤T.Q.Y.rank+T.Q.Y.rank := by
  have a:=T.coreLarge
  have b:=T.Q.Y.core
  omega

def twiceTriple : Triple (Fin (T.Q.Y.rank+T.Q.Y.rank)) :=
  ⟨⟨0,by have := twice_large (T:=T); omega⟩,⟨1,by have := twice_large (T:=T); omega⟩,
   ⟨2,by have := twice_large (T:=T); omega⟩,
    by intro h; have z:=congrArg Fin.val h; change 0=1 at z; omega,
    by intro h; have z:=congrArg Fin.val h; change 1=2 at z; omega,
    by intro h; have z:=congrArg Fin.val h; change 0=2 at z; omega⟩

theorem matching_short :
    ∀ i j h,h<2*T.b₂→J.L.P.old ⟨j,i,h⟩=J.R.P.old ⟨j,i,h⟩ := by
  intro i j h small
  have deep := T.deepOrdinary
  have eq := J.oldPrefix i j (h+1) (by omega)
  rw [←ofCounts_cast,←ofCounts_cast] at eq
  change ((-J.L.P.old ⟨j,i,h⟩:Int):K)=((-J.R.P.old ⟨j,i,h⟩:Int):K) at eq
  have ee:=WeightedJetNormal.int_cast_faithful eq
  omega

theorem high_stable_match_iff (U : SFTDimension.Iso A B)
    (c : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H)
    {H : Nat} (pos : 0<H) (bigD : J.DL.bound<H) (bigJ : J.DR.bound<H) :
    Stable (2*T.b₂-1) (readUnit (packedAuto c.defect) T.r) ↔
      ∀ p,0<p→p≤2*T.b₂→sg (matchSystem J.DL J.DR bigD bigJ pos (J.I U)) p=Signed.chi (J.I U) p := by
  let l : T.Q.Y.rank≤T.Q.Y.rank+T.Q.Y.rank := by omega
  have pr : 0<2*T.b₂ := by have := b₂_positive (T:=T);omega
  have deep := T.deepOrdinary
  have act : ∀ x,quotientMap J.DR (projectAt l (c.L.f x))=(J.I U).act (quotientMap J.DL (projectAt l x)) := by
    intro x
    rw [projectAt_projectFree]
    exact c.quotient x
  have eq : compose (readK (K:=K) c.L.f) (ActiveBoard.pad (inc l) (logicalPresentation (K:=K) J.L.P.old)) =
      compose (ActiveBoard.pad (inc l) (logicalPresentation J.R.P.old)) (readK c.R.f) := by
    have ec : c.L.f.comp (twicePres J.DL).F=(twicePres J.DR).F.comp c.R.f := Comparison.hom_ext c.exact
    rw [←ExactBalancedCompiler.twice_read J.DL J.L.P.oldGood,←ExactBalancedCompiler.twice_read J.DR J.R.P.oldGood,
      ←readK_comp,←readK_comp,ec]
  exact stable_comparison_match_iff J.DL J.DR (J.I U) l J.L.P.oldGood J.R.P.oldGood
    twiceTriple pr (N:=T.H-1) (by omega) c.L c.R
    (fun x=>WeightedCrossLift.weakenCong (by omega) (c.lateL x))
    (fun x=>WeightedCrossLift.weakenCong (by omega) (c.lateR x)) act eq
    J.matching_short pos bigD bigJ

#print axioms high_stable_match_iff
end Skeleton.Candidate
end
end SFTDimension.PreparedActualExistence

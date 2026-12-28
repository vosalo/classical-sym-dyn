import SFTDimension.ComparisonPaddingReadout

/-! Read any exact ordinary weighted comparison using the intrinsic
signed character. Unlike `isolated_word_cost_iff`, neither weighted
table is required to contain an isolated calibration row. -/
namespace SFTDimension.Signed.Countdown
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol LayerSymbol.Poly DelaySort RelativeRankDescent RelativeFiniteCover
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction RotationStage.Family IsoRelative ComparisonPadding
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false

variable {d : Nat} {A B : Counts d}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}
variable (D : Data (lab A)) (J : Data (lab B))
variable (U : SFTDimension.Iso D.graph J.graph)

/-- The low relative defect class of the supplied exact comparison is
zero exactly when the intrinsic signed character agrees with the
canonical short-period matching. The ordinary word pair must be high
and have the stated quotient action; these are finite exact algebraic
hypotheses, not hidden positive recoding hypotheses. -/
theorem general_word_cost_iff (ga : Good A) (gb : Good B)
    (T : Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (F : Hom (Stream.M d) (Stream.M d))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=U.act (quotientMap D x))
    (eq : leftApply u (presentation (ofCounts A))=rightApply w (presentation (ofCounts B)))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→chi (chartOrdered D J pos bigD bigJ U) p=0 := by
  let k := max D.bound J.bound+1
  have ba : TableBound (ofCounts A) k := fun i j h hh=>
    PhysicalCountdown.TableChart.bound (H:=k) D (by dsimp [k];omega) ⟨j,i,h⟩ hh ga
  have bb : TableBound (ofCounts B) k := fun i j h hh=>
    PhysicalCountdown.TableChart.bound (H:=k) J (by dsimp [k];omega) ⟨j,i,h⟩ hh gb
  apply general_comparison_iff T hb depth hu hw (ofCounts A) (ofCounts B) k ba bb (fun i j h=>gb _)
    (chi (chartOrdered D J pos bigD bigJ U)) eq _ (fun p hp=>chi_bound _ hp)
  intro H' pos' big
  have d':D.bound<H' := by dsimp [k] at big;omega
  have j':J.bound<H' := by dsimp [k] at big;omega
  refine ⟨chi (chartOrdered D J pos' d' j' U),
    chart_word_walk D J pos' d' j' U ga gb u F read act,?_⟩
  intro p hp small
  exact comparison_chi_height_independent D J d' j' pos' U bigD bigJ pos he hp small

theorem general_word_match_iff (ga : Good A) (gb : Good B)
    (T : Triple (Fin d))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin d)} (hu : Jet N u) (hw : Jet N w)
    (F : Hom (Stream.M d) (Stream.M d))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=U.act (quotientMap D x))
    (eq : leftApply u (presentation (ofCounts A))=rightApply w (presentation (ofCounts B)))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔
      ∀ p,0<p→p≤b→sg (matchSystem D J bigD bigJ pos U) p=chi U p := by
  rw [general_word_cost_iff D J U ga gb T hb depth hu hw F read act eq he pos bigD bigJ]
  constructor <;> intro h p hp le
  · exact (chart_zero_iff_match D J U pos bigD bigJ hp).mp (h p hp le)
  · exact (chart_zero_iff_match D J U pos bigD bigJ hp).mpr (h p hp le)

#print axioms general_word_cost_iff
#print axioms general_word_match_iff
end
end SFTDimension.Signed.Countdown

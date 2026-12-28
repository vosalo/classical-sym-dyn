import SFTDimension.StableChartWalk
import SFTDimension.PackedStablePadding

/-! The finite signed obstruction can be read on a padded high
comparison without assuming a single fixed-rank ordinary elementary
word. The appended zero rows have no dynamical or dimension cost. -/
namespace SFTDimension.Signed.Countdown.ComparisonPadding
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol LayerSymbol.Poly DelaySort RelativeRankDescent RelativeFiniteCover
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction RotationStage.Family IsoRelative ComparisonPadding
open StableWeightedNormal PackedStablePadding StreamBalancedEndpoint StableComparisonInvariant
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false

variable {d a : Nat} {A B : Counts d}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}
variable (D : Data (lab A)) (J : Data (lab B))
variable (U : SFTDimension.Iso D.graph J.graph)

theorem padded_word_cost_iff_stream (ga : Good A) (gb : Good B)
    (T : Triple (Fin (d+a)))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin (d+a))} (hu : Jet N u) (hw : Jet N w)
    (act : ∀ i,quotientMap J (projectFree d a ((wordExpr u i).stream))=
      U.act (quotientMap D (projectFree d a (gen i))))
    (eq : leftApply u (presentation (tableSum (ofCounts A) (zeroTable a)))=
      rightApply w (presentation (tableSum (ofCounts B) (zeroTable a))))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→chi (chartOrdered D J pos bigD bigJ U) p=0 := by
  let k := max D.bound J.bound+1
  have ba : TableBound (ofCounts A) k := fun i j h hh=>
    PhysicalCountdown.TableChart.bound (H:=k) D (by dsimp [k];omega) ⟨j,i,h⟩ hh ga
  have bb : TableBound (ofCounts B) k := fun i j h hh=>
    PhysicalCountdown.TableChart.bound (H:=k) J (by dsimp [k];omega) ⟨j,i,h⟩ hh gb
  have pa : TableBound (tableSum (ofCounts A) (zeroTable a)) k := by simpa using tableSum_bound ba (zeroTable_bound a)
  have pb : TableBound (tableSum (ofCounts B) (zeroTable a)) k := by simpa using tableSum_bound bb (zeroTable_bound a)
  have posB : ∀ i j h,0≤tableSum (ofCounts B) (zeroTable a) i j h := by
    intro i j h
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · rw [tableSum_ll];exact gb _
    · rw [tableSum_lr];exact Int.le_refl _
    · rw [tableSum_rl];exact Int.le_refl _
    · rw [tableSum_rr];exact Int.le_refl _
  apply general_comparison_iff T hb depth hu hw _ _ k pa pb posB
    (chi (chartOrdered D J pos bigD bigJ U)) eq _ (fun p hp=>chi_bound _ hp)
  intro H' pos' big
  have d':D.bound<H' := by dsimp [k] at big;omega
  have j':J.bound<H' := by dsimp [k] at big;omega
  refine ⟨chi (chartOrdered D J pos' d' j' U),
    chart_word_walk_padded_stream D J d' j' U ga gb u act,?_⟩
  intro p hp small
  exact comparison_chi_height_independent D J d' j' pos' U bigD bigJ pos he hp small

theorem padded_word_cost_iff (ga : Good A) (gb : Good B)
    (T : Triple (Fin (d+a)))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin (d+a))} (hu : Jet N u) (hw : Jet N w)
    (F : Hom (Stream.M (d+a)) (Stream.M (d+a)))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (projectFree d a (F x))=U.act (quotientMap D (projectFree d a x)))
    (eq : leftApply u (presentation (tableSum (ofCounts A) (zeroTable a)))=
      rightApply w (presentation (tableSum (ofCounts B) (zeroTable a))))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔ ∀ p,0<p→p≤b→chi (chartOrdered D J pos bigD bigJ U) p=0 := by
  apply padded_word_cost_iff_stream D J U ga gb T hb depth hu hw _ eq he pos bigD bigJ
  intro i
  rw [stream_word_of_read r u F read,act]

theorem padded_word_match_iff_stream (ga : Good A) (gb : Good B)
    (T : Triple (Fin (d+a)))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin (d+a))} (hu : Jet N u) (hw : Jet N w)
    (act : ∀ i,quotientMap J (projectFree d a ((wordExpr u i).stream))=
      U.act (quotientMap D (projectFree d a (gen i))))
    (eq : leftApply u (presentation (tableSum (ofCounts A) (zeroTable a)))=
      rightApply w (presentation (tableSum (ofCounts B) (zeroTable a))))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔
      ∀ p,0<p→p≤b→sg (matchSystem D J bigD bigJ pos U) p=chi U p := by
  rw [padded_word_cost_iff_stream D J U ga gb T hb depth hu hw act eq he pos bigD bigJ]
  constructor <;> intro h p hp le
  · exact (chart_zero_iff_match D J U pos bigD bigJ hp).mp (h p hp le)
  · exact (chart_zero_iff_match D J U pos bigD bigJ hp).mpr (h p hp le)

theorem padded_word_match_iff (ga : Good A) (gb : Good B)
    (T : Triple (Fin (d+a)))
    {N b : Nat} (hb:0<b) (depth:2*(b+1)≤N+1)
    {u w : W (Fin (d+a))} (hu : Jet N u) (hw : Jet N w)
    (F : Hom (Stream.M (d+a)) (Stream.M (d+a)))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (projectFree d a (F x))=U.act (quotientMap D (projectFree d a x)))
    (eq : leftApply u (presentation (tableSum (ofCounts A) (zeroTable a)))=
      rightApply w (presentation (tableSum (ofCounts B) (zeroTable a))))
    (he : ∀ i j h,h<b→A ⟨j,i,h⟩=B ⟨j,i,h⟩)
    {H : Nat} (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H) :
    Rel (b-1) false (u*w⁻¹) 1 ↔
      ∀ p,0<p→p≤b→sg (matchSystem D J bigD bigJ pos U) p=chi U p := by
  rw [padded_word_cost_iff D J U ga gb T hb depth hu hw F read act eq he pos bigD bigJ]
  constructor <;> intro h p hp le
  · exact (chart_zero_iff_match D J U pos bigD bigJ hp).mp (h p hp le)
  · exact (chart_zero_iff_match D J U pos bigD bigJ hp).mpr (h p hp le)

#print axioms padded_word_match_iff_stream
#print axioms padded_word_cost_iff
#print axioms padded_word_match_iff
end
end SFTDimension.Signed.Countdown.ComparisonPadding

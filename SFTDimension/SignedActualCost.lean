import SFTDimension.SignedStageInterpretation
import SFTDimension.PhysicalCountdownTable

/-! A supplied actual private-subdivision conjugacy and a (possibly
signed) delayed polynomial comparison with exactly its quotient action
are calibrated on one and the same physical time-one countdown clock. -/
namespace SFTDimension.Signed.Countdown
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol.Poly DelaySort
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint
open OrderedWordEndpoint
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {d : Nat} {A B : Counts d}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

noncomputable section

def chartHom {H : Nat} (D : Data (lab B)) (big : D.bound<H) (pos : 0<H) :
    Hom (limit D.graph) (limit (graph pos (natTable B))) :=
  dimHom (PlaqueAction.canonical (chart D big pos)) (PlaqueAction.canonical_morphism _)

theorem chartHom_gen {H : Nat} (D : Data (lab B)) (big : D.bound<H) (pos : 0<H)
    (i : Fin d) : chartHom D big pos (quotientMap D (gen i))=
      Dim.stage (graph pos (natTable B)) 0 (baseVec pos i) := by
  change PlaqueAction.canonical (chart D big pos) (quotientMap D (WeightedPresentation.e i))=_
  rw [quotient_origin,chart_base]
  rfl

theorem word_action_on_private {H : Nat} (D : Data (lab B)) (big : D.bound<H) (pos : 0<H)
    (u : W (Fin d)) (F : Hom (Stream.M d) (Stream.M d))
    (eq : (readW r u).f=readK (K:=K) F) (i : Fin d) :
    (wordExpr u i).interpret (limit (graph pos (natTable B)))
        (fun j=>Dim.stage (graph pos (natTable B)) 0 (baseVec pos j))=
      chartHom D big pos (quotientMap D (F (gen i))) := by
  simp only [←chartHom_gen D big pos]
  exact interpret_word_of_read r u F eq ((chartHom D big pos).comp (quotientMap D)) i

theorem delayed_actual_cost (D : Data (lab A)) (J : Data (lab B))
    (ga : Good A) (gb : Good B) (f : BlockIso D.graph J.graph)
    {b : Nat} (hb : 0<b) {weights : Fin d→Nat}
    {U V : AnalyticMatrix.Unit K d r} (gu : Generated b weights U) (gv : Generated b weights V)
    (eq : compose U.f (MarkedBorder.logicalPresentation A)=
      compose (MarkedBorder.logicalPresentation B) V.f)
    (F : Hom (Stream.M d) (Stream.M d)) (read : U.f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=PlaqueAction.canonical f (quotientMap D x)) :
    ∃ (H : Nat) (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H),
      ∀ n : Nat,0<n → n<b →
        Periodic.sg (PeriodicAction.action (compare D bigD J bigJ pos f)) n=0 := by
  have boundA : TableBound (ofCounts A) (D.bound+1) :=
    fun i j h hh=>PhysicalCountdown.TableChart.bound (H:=D.bound+1) D (by omega) ⟨j,i,h⟩ hh ga
  have eq' : compose U.f (castPoly (presentation (ofCounts A)))=
      compose (castPoly (presentation (ofCounts B))) V.f := by
    rw [ofCounts_cast,ofCounts_cast,eq]
  obtain ⟨u,v,lu,lv,eu,ev,realize⟩:=
    generated_endpoint hb gu gv (ofCounts A) (ofCounts B) (D.bound+1) boundA eq'
  let H:=D.bound+J.bound+2*(wordDegree u+wordDegree v)+3
  have pos : 0<H := by dsimp [H];omega
  have bigD : D.bound<H := by dsimp [H];omega
  have bigJ : J.bound<H := by dsimp [H];omega
  obtain ⟨p⟩:=realize H pos (by dsimp [H];omega)
  have ea : table (natTable (H:=H) A)=ofCounts A := table_exact D bigD ga
  have eb : table (natTable (H:=H) B)=ofCounts B := table_exact J bigJ gb
  have ei : integral (graph pos (natTable B))=clock pos (ofCounts B) := by rw [signed_clock,eb]
  let w := RelationStrip.castEnds (congrArg (clock pos) ea.symm) (congrArg (clock pos) eb.symm) p.walk
  have base : ∀ i : Fin d,
      PlaqueAction.canonical (chart J bigJ pos) (PlaqueAction.canonical f (D.gen 0 i))=
        Dim.stage (graph pos (natTable B)) p.lag (p.product (baseVec pos i)) := by
    intro i
    rw [p.stage_action _ ei i,word_action_on_private J bigJ pos u F (congrArg AnalyticMatrix.Unit.f eu |>.trans read),act]
    change _ = PlaqueAction.canonical (chart J bigJ pos) (PlaqueAction.canonical f (quotientMap D (WeightedPresentation.e i)))
    rw [quotient_origin]
  refine ⟨H,pos,bigD,bigJ,fun n hn hbnd=>?_⟩
  rw [←walk_calibrates D bigD J bigJ pos f w base n hn]
  exact (RelationStrip.cast_value _ _ p.walk n).trans (p.cost_zero n hn hbnd)

#print axioms delayed_actual_cost
end
end SFTDimension.Signed.Countdown

import SFTDimension.SignedActualCost
import SFTDimension.RotorComparisonReadout

/-! No first conjugacy is needed to place a chosen quotient isomorphism
on a common reflected clock. The resulting signed walk has its intrinsic
signed character; we retain, rather than discard, the chart corrections. -/
namespace SFTDimension.Signed.Countdown
open Rectangle MergeRouteAction Whitehead PresentationModel
open PhysicalCountdown PhysicalCountdown.TableChart
open WeightedPresentation WeightedTableDet FreePolynomialMatrix
open LayerSymbol.Poly DelaySort
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint OrderedWordEndpoint
open Periodic PeriodicAction
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false

def blockOrdered {d e : Nat} {A : Mat d d} {B : Mat e e} (F : BlockIso A B) : SFTDimension.Iso A B :=
  Classical.choose (TrackedWindows.all_traversal F)

theorem blockOrdered_tracks {d e : Nat} {A : Mat d d} {B : Mat e e} (F : BlockIso A B) :
    Tracks (blockOrdered F).act F.act := Classical.choose_spec (TrackedWindows.all_traversal F)

theorem blockOrdered_act {d e : Nat} {A : Mat d d} {B : Mat e e} (F : BlockIso A B) :
    (blockOrdered F).act=PlaqueAction.canonical F := (PlaqueAction.canonical_eq (blockOrdered_tracks F)).symm

theorem blockOrdered_inv {d e : Nat} {A : Mat d d} {B : Mat e e} (F : BlockIso A B) :
    (blockOrdered F).inv=PlaqueAction.canonical F.flip :=
  (PlaqueAction.canonical_eq (blockOrdered_tracks F).reverse).symm

variable {d H : Nat} {A B : Counts d}
variable (D : Data (lab A)) (J : Data (lab B))
variable (pos : 0<H) (bigD : D.bound<H) (bigJ : J.bound<H)
variable (U : SFTDimension.Iso D.graph J.graph)

def chartOrdered : SFTDimension.Iso (graph pos (natTable A)) (graph pos (natTable B)) :=
  ((blockOrdered (chart D bigD pos)).flip.thenIso U).thenIso (blockOrdered (chart J bigJ pos))

theorem chartOrdered_base (i : Fin d) :
    (chartOrdered D J pos bigD bigJ U).act (Dim.stage (graph pos (natTable A)) 0 (baseVec pos i)) =
      PlaqueAction.canonical (chart J bigJ pos) (U.act (D.gen 0 i)) := by
  change (blockOrdered (chart J bigJ pos)).act
    (U.act ((blockOrdered (chart D bigD pos)).inv (Dim.stage _ _ _)))=_
  rw [blockOrdered_act,blockOrdered_inv]
  change PlaqueAction.canonical (chart J bigJ pos) (U.act (PlaqueAction.canonical (chart D bigD pos).flip (Dim.stage _ 0 (unitVec (base pos i)))))=_
  rw [inv_base D bigD pos i 0]

theorem chartOrdered_cost (n : Nat) (hn : 0<n) :
    chi (chartOrdered D J pos bigD bigJ U) n=
      ((sg (action (chart D bigD pos).flip) n + chi U n)%n+sg (action (chart J bigJ pos)) n)%n := by
  unfold chartOrdered
  rw [chi_comp _ _ hn,chi_comp _ _ hn,
    ←Tracks.readout (U:=(blockOrdered (chart D bigD pos)).flip) (F:=(chart D bigD pos).flip) ((blockOrdered_tracks (chart D bigD pos)).reverse) hn,
    ←Tracks.readout (blockOrdered_tracks (chart J bigJ pos)) hn]

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : {x : K // 0≤x}}

open RotationStage.Family
theorem chart_word_walk (ga : Good A) (gb : Good B) (u : W (Fin d))
    (F : Hom (Stream.M d) (Stream.M d))
    (read : (readW r u).f=readK (K:=K) F)
    (act : ∀ x,quotientMap J (F x)=U.act (quotientMap D x)) :
    Nonempty (CrossActs pos (ofCounts A) (ofCounts B) u
      (chi (chartOrdered D J pos bigD bigJ U))) := by
  have ea : integral (graph pos (natTable A))=clock pos (ofCounts A) := by
    rw [signed_clock,table_exact D bigD ga]
    rfl
  have eb : integral (graph pos (natTable B))=clock pos (ofCounts B) := by
    rw [signed_clock,table_exact J bigJ gb]
    rfl
  let V:=chartOrdered D J pos bigD bigJ U
  let p:=realizeIso V
  let w:=RelationStrip.castEnds ea eb p.w
  refine ⟨⟨integral p.R,p.k,w,?_,?_⟩⟩
  · intro i
    simp only [same,push,Nat.zero_add]
    change StageEq (clock pos (ofCounts B)) p.k (p.R (baseVec pos i))
      ((wordExpr u i).eval (clock pos (ofCounts B)) (baseVec pos)).1
      ((wordExpr u i).eval (clock pos (ofCounts B)) (baseVec pos)).2
    rw [←eb]
    apply stageEq_of_dim
    rw [Expr.stage_interpret,word_action_on_private J bigJ pos u F read,act]
    change Dim.stage (graph pos (natTable B)) p.k (p.R (baseVec pos i))=
      PlaqueAction.canonical (chart J bigJ pos) (U.act (quotientMap D (WeightedPresentation.e i)))
    rw [quotient_origin,←chartOrdered_base D J pos bigD bigJ U i]
    simpa only [Nat.zero_add] using (p.represents 0 (baseVec pos i)).symm
  · intro n hn
    rw [RelationStrip.cast_value]
    rfl

#print axioms chartOrdered_base
#print axioms chartOrdered_cost
#print axioms chart_word_walk
end
end SFTDimension.Signed.Countdown

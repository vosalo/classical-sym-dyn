import SFTDimension.FlexCutLayer
import SFTDimension.FlexHull
import SFTDimension.FlexReciprocal

/-! A vector whose cut reaches the upper endpoint is fixed at every
positive-width leaf after removing the common scalar. The right branch
hypothesis is vacuous at this level. -/
namespace SFTDimension.ClockTrace.Flex.Frame
open Lean.Grind Semiring OrderGraph OrderGraph.RationalCoordinate
open OrderGraph.Normalization (scale zero minus)
variable {n m : Nat} {T : Setup n} {a : RingQ T} {p : Node m (count T)}

theorem cut_top (L : Frame T a p) {l : List (VecQ m)} {u : VecQ m → Rat}
    {c : Rat} (hc : 0≤c) (x : VecQ m) (inl : x≠zero→x∈l) (high : c≤u x) :
    cutOperator u L.hull_proj c l x = scale c x := by
  have hw : Normalization.Space (fun z : VecQ m=>z=zero) := by
    refine ⟨rfl,?_,?_⟩
    · rintro _ _ rfl rfl
      funext i; exact add_zero _
    · rintro r _ rfl
      funext i; exact mul_zero _
  have j := cut_layer_aux (a₁:=u) (H:=L.hull_proj) (c:=c) (x:=x) hw l
    (fun _=>False) hc (by
      intro _ _ Q _ inc
      by_cases e : x=zero
      · rw [e,(L.hull_proj Q).lin.zero]
      · exact L.hull_fix Q _ (hull_in T p (inc _ (inl e) high))) (by
      intro _ imp
      exact False.elim (by grind))
  rw [show cutLength 0 c c=c by unfold cutLength; grind] at j
  change minus (cutOperator u L.hull_proj c l x) (scale c x)=zero at j
  funext i
  have e := congrFun j i
  simp only [minus,zero] at e
  grind

theorem cut_endpoint (L : Frame T a p) {l : List (VecQ m)} {g : Gauge m} {b : Nat}
    (pb : 0<b) (x : VecQ m) (inl : x≠zero→x∈l) (small : g.len x ≤ (b:Rat)) :
    cutOperator (fun y=>(max (b:Rat) (g.len y))⁻¹) L.hull_proj (b:Rat)⁻¹ l x =
      scale (b:Rat)⁻¹ x := by
  apply cut_top L (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pb))) x inl
  rw [show max (b:Rat) (g.len x)=(b:Rat) by grind]
  exact Std.le_refl _

#print axioms cut_endpoint
end SFTDimension.ClockTrace.Flex.Frame

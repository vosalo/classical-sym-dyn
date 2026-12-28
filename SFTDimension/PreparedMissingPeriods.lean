import SFTDimension.PreparedFamilyCharts
import SFTDimension.IsolatedInventoryCount
import SFTDimension.PeriodBound

/-! Preparing a low class cancellation chart cannot create a missing least
period.  Skipping a chart requires a separate vanishing certificate. -/
namespace SFTDimension.WeightedPresentation
open Whitehead PresentationModel Stream Rectangle MergeRouteAction UnitPhase PrivateUnit Bipartite Dim Retiming
open Stream.SeriesSlot DirectCut Recut Precision Shear Interpolate PeriodBound
noncomputable section

variable {d n k l : Nat} {A : Counts (d+2)}

/-- A named weighted self-loop, even in a nonessential graph, produces a
point of exactly its duration in the physical unit-time subdivision. -/
theorem weightedLoop_least {e : Nat} {α : Type} {E : α → Edge e}
    (V : VertexNames E) (N : UnitPhase.Names E) (a : α)
    (h : (E a).src=(E a).dst) :
    Least (weightedLoopPoint V N a h 0) ((E a).extra+1) := by
  let x := weightedLoopPoint V N a h 0
  let p := (E a).extra+1
  have ppos : 0<p := by dsimp [p]; omega
  have plen : (p:Int)=(E a).len := rfl
  refine ⟨ppos,?_,?_⟩
  · apply Point.ext; funext i
    change unitArrow V N ((weightedLoopSeq a h 0).word ((p:Int)+i)) =
      unitArrow V N ((weightedLoopSeq a h 0).word i)
    congr 1
    apply Phase.ext
    · rfl
    · change ((((p:Int)+i)-0)%(E a).len).toNat = ((i-0)%(E a).len).toNat
      rw [plen,Int.add_comm (E a).len i,Int.sub_zero,Int.sub_zero,Int.add_emod_right]
  · intro j pos small eq
    have H := congrArg (fun y : Point (PrivateUnit.graph V N) => (PrivateUnit.toSeq V N y).word 0) eq
    change PrivateUnit.phase V N (unitArrow V N ((weightedLoopSeq a h 0).word ((j:Int)+0))) =
      PrivateUnit.phase V N (unitArrow V N ((weightedLoopSeq a h 0).word 0)) at H
    simp only [PrivateUnit.phase_arrow,Int.add_zero] at H
    have h' := congrArg Phase.offset H
    change (((j:Int)-0)%(E a).len).toNat = ((0-0)%(E a).len).toNat at h'
    rw [Int.sub_zero,Int.sub_zero,Int.zero_emod,Int.toNat_zero,
      Int.emod_eq_of_lt (by omega) (by have := plen; omega),Int.toNat_natCast] at h'
    omega

variable (G : Data (lab A)) {O : Order d}

theorem Sparse.period (hp : 0<l) (s : Sparse A O l k) : ∃ x : Point G.graph, Least x l := by
  let a : Letter A := ⟨⟨index O .a,index O .a,l-1⟩,0,by rw [s.principal]; omega⟩
  let x := weightedLoopPoint G.V G.N a rfl 0
  have h := weightedLoop_least G.V G.N a rfl
  change Least x (l-1+1) at h
  exact ⟨x,by simpa only [Nat.sub_add_cancel (by omega : 1≤l)] using h⟩

theorem period_transport {d' e' : Nat} {B : Mat d' d'} {C : Mat e' e'}
    (F : BlockIso B C) (x : Point B) (h : Least x l) : Least (F.act x) l :=
  ⟨h.1,(F.period x l).mpr h.2.1,fun j pos small eq=>h.2.2 j pos small ((F.period x j).mp eq)⟩

/-- Neither a large reserve nor auxiliary vertices can manufacture the
principal loops at missing periods using time-one conjugacies. -/
theorem missing_chart {r : Nat} {B : Mat r r}
    (F : BlockIso G.graph B) (hp : 0<l) (miss : ¬∃ x : Point B, Least x l) :
    ¬Sparse A O l k := by
  intro s
  obtain ⟨x,h⟩ := s.period G hp
  exact miss ⟨F.act x,period_transport F x h⟩

/-- No cut is needed when the next low relative class has already vanished.
This is the precise sufficient gap certificate, not a consequence of the
mere absence of a periodic point. -/
theorem skip_layer {W : Space} {P Q : Pres d W} {U V : Auto (Board d)}
    (s : ModelPair n k P Q U V) (vanish : EqualAt (n+1) U V) :
    ModelPair (n+1) k P Q U V := ⟨s.link,s.act,s.ready.1,s.ready.2.1,vanish⟩

#print axioms weightedLoop_least
#print axioms missing_chart
#print axioms skip_layer
end
end SFTDimension.WeightedPresentation

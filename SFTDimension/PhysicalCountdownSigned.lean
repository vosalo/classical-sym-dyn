import SFTDimension.PhysicalCountdownChart
import SFTDimension.SignedCountdownCalibration

/-! The physical graph charts are actual (signed) walks with exact marked
base action and actual SG cost. No unproved identification of a signed
path with a block code occurs. -/
namespace SFTDimension.PhysicalCountdown
open Rectangle UnitPhase Bipartite Signed Signed.Countdown Signed.Countdown.CutStrip Signed.RelationStrip
open Periodic PeriodicAction
noncomputable section

variable {d H : Nat} (pos : 0 < H)
variable (r : Fin d → Fin d → Fin H → Nat)
variable (V : PrivateUnit.VertexNames (edge r)) (N : UnitPhase.Names (edge r))

theorem stageEq_of_dim {e : Nat} {B : Mat e e} {k l : Nat} {x y : Vec e}
    (h : Dim.stage B k x=Dim.stage B l y) : StageEq (integral B) k x l y := by
  obtain ⟨t,ht⟩ := Dim.eq_stage.mp h
  refine ⟨t+k+l,by omega,by omega,?_⟩
  rw [ZMat.iter_integral,ZMat.iter_integral]
  exact ht _ (by omega)

theorem dim_of_stageEq {e : Nat} {B : Mat e e} {k l : Nat} {x y : Vec e}
    (h : StageEq (integral B) k x l y) : Dim.stage B k x=Dim.stage B l y := by
  obtain ⟨t,hk,hl,ht⟩ := h.all_later
  apply Dim.eq_stage.mpr
  refine ⟨t,fun n hn=>?_⟩
  have he := ht n hn
  rwa [ZMat.iter_integral,ZMat.iter_integral] at he

theorem block_walk {e f : Nat} {A : Mat e e} {B : Mat f f} (F : BlockIso A B) :
    ∃ (R : Mat e f) (k : Nat) (w : Walk (integral A) (integral B) (integral R) k),
      Represents (PlaqueAction.canonical F) R k ∧ ∀ n : Nat,0<n → w.value n=sg (action F) n := by
  obtain ⟨G,tr,e⟩ := PlaqueAction.canonical_tracks F
  obtain ⟨R,k,w,hr,hv⟩ := Signed.traversal tr
  exact ⟨R,k,w,hr,fun n hn => (hv n hn).trans (congrArg (fun P=> sg P n) (action_ext G F (congrFun e)))⟩

theorem chart_walk :
    ∃ (R : Mat V.size (d*H)) (k : Nat)
      (w : Walk (integral (PrivateUnit.graph V N)) (clock pos (table r)) (integral R) k),
      (∀ i : Fin V.size,StageEq (clock pos (table r)) k (R (unitVec i)) 0
        (unitVec (collapseIndex pos r V i))) ∧
      ∀ n : Nat,0<n → w.value n=sg (action (block pos r V N)) n := by
  obtain ⟨R,k,w,hr,hv⟩ := block_walk (block pos r V N)
  refine ⟨R,k,castEnds rfl (signed_clock pos r) w,?_,?_⟩
  · intro i
    rw [←signed_clock pos r]
    apply stageEq_of_dim
    have e := hr 0 (unitVec i)
    rw [canonical_collapse,Dim.map_stage,collapse_row,Nat.zero_add] at e
    exact e.symm
  · intro n hn
    rw [cast_value rfl (signed_clock pos r) w n]
    exact hv n hn

/-- The inverse chart sends countdown base generators back to literal
original generators at the same time cut, not one tick further.
All intermediate inverses are those of actual block conjugacies. -/
theorem inverse_base (i : Fin d) (k : Nat) :
    PlaqueAction.canonical (block pos r V N).flip (Dim.stage (graph pos r) k (unitVec (base pos i))) =
      Dim.stage (PrivateUnit.graph V N) k (unitVec (V.name (.orig i))) := by
  rw [←canonical_base pos r V N i k]
  change (PlaqueAction.canonical (block pos r V N).flip ∘ PlaqueAction.canonical (block pos r V N)) _ = _
  rw [←PlaqueAction.canonical_comp]
  have e := PlaqueAction.tracks_unique (PlaqueAction.canonical_tracks ((block pos r V N).thenIso (block pos r V N).flip))
    (show Tracks id (((block pos r V N).thenIso (block pos r V N).flip).act) from
      ⟨BlockIso.ident _,Traversal.nil _,funext ((block pos r V N).left) |>.symm⟩)
  rw [e]; rfl

theorem inverse_walk :
    ∃ (R : Mat (d*H) V.size) (k : Nat)
      (w : Walk (clock pos (table r)) (integral (PrivateUnit.graph V N)) (integral R) k),
      (∀ i : Fin d,StageEq (integral (PrivateUnit.graph V N)) k (R (unitVec (base pos i))) 0
        (unitVec (V.name (.orig i)))) ∧
      ∀ n : Nat,0<n → w.value n=sg (action (block pos r V N).flip) n := by
  obtain ⟨R,k,w,hr,hv⟩ := block_walk (block pos r V N).flip
  refine ⟨R,k,castEnds (signed_clock pos r) rfl w,?_,?_⟩
  · intro i
    apply stageEq_of_dim
    have e := hr 0 (unitVec (base pos i))
    rw [inverse_base,Nat.zero_add] at e
    exact e.symm
  · intro n hn
    rw [cast_value (signed_clock pos r) rfl w n]
    exact hv n hn

#print axioms chart_walk
#print axioms inverse_walk
end
end SFTDimension.PhysicalCountdown

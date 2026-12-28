import SFTDimension.ForkMenu

/-! Any finite reachability order. Only one endpoint is required to have
aperiodic recurrent components. Transient vertices and the empty shift
are included. -/
namespace SFTDimension.Shear
open Signed Signed.Effective Components BridgeTransport
open PreparedActualExistence PeriodicAction PlaqueAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def Aperiodic (A : Mat d d) := ∀ C : Component A, Primitive C.matrix

theorem Aperiodic.across (x : Aperiodic A) (v : Strong A B) : Aperiodic B :=
  (recurrent_wait_iff B).mp (wait_preserved v ((recurrent_wait_iff A).mpr x))

def compareAll (A : Mat d d) (B : Mat e e) : Option Bool :=
  let a := prune A
  let b := prune B
  if hasWait a.M then
    some (if hasWait b.M then dag a.M b.M else false)
  else if hasWait b.M then some false else none

theorem compare_spec (A : Mat d d) (B : Mat e e) :
    match compareAll A B with
    | none => ¬ Aperiodic A ∧ ¬ Aperiodic B
    | some t => (Aperiodic A ∨ Aperiodic B) ∧ (t = true ↔ Strong A B) := by
  have ha : hasWait (prune A).M = true ↔ Aperiodic A := prune_components A
  have hb : hasWait (prune B).M = true ↔ Aperiodic B := prune_components B
  unfold compareAll
  dsimp only
  by_cases a : hasWait (prune A).M = true
  · rw [if_pos a]
    refine ⟨.inl (ha.mp a),?_⟩
    by_cases b : hasWait (prune B).M = true
    · rw [if_pos b,dag_iff (hasWait_iff.mp a) (hasWait_iff.mp b)]
      exact ⟨fun h => (prune A).chain.trans (h.trans (prune B).chain.symm),
        fun h => (prune A).chain.symm.trans (h.trans (prune B).chain)⟩
    · rw [if_neg b]
      exact iff_of_false (by decide) (fun h => b (hb.mpr ((ha.mp a).across h)))
  · rw [if_neg a]
    by_cases b : hasWait (prune B).M = true
    · rw [if_pos b]
      exact ⟨.inr (hb.mp b),iff_of_false (by decide) (fun h => a (ha.mpr ((hb.mp b).across h.symm)))⟩
    · rw [if_neg b]
      exact ⟨mt ha.mpr a,mt hb.mpr b⟩

def shrink (v : Data A B) : Data (prune A).M (prune B).M :=
  ⟨_,_,(prune A).lag+(v.k+v.l),(prune B).lag,
    compose_se (compose_se (prune A).pair.se.flip v.h) (prune B).pair.se⟩

def realizes (v : Data A B) : Bool := dagMarked (shrink v)

theorem realizes_iff (x : Aperiodic A) (v : Data A B) :
    realizes v = true ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  have y := wait_se v.h ((recurrent_wait_iff A).mpr x)
  rw [realizes,dagMarked_iff ((prune A).cofinite.mpr ((recurrent_wait_iff A).mpr x))
    ((prune B).cofinite.mpr y),realizes_iff_path,
    ←attain_path (V:=v.iso.act) (map_rep v.P v.h.forward v.k) v.h.forward]
  exact rebase (reverse_product (prune A).pair) (prune B).pair.forget v.h.forward

theorem dimension_range (x : Aperiodic A) (u : Iso A B) :
    (∃ F : BlockIso A B, canonical F = u.act) ↔
      ∃ v : Data A B, u.act = v.iso.act ∧ realizes v = true := by
  constructor
  · intro h
    obtain ⟨R,S,k,l,a,e⟩ := present u
    refine ⟨⟨R,S,k,l,a⟩,e,(realizes_iff x _).mpr ?_⟩
    rw [e] at h; exact h
  · rintro ⟨v,e,h⟩
    rw [e]; exact (realizes_iff x v).mp h

variable (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e)
  (R : RawMatrixDecision.Rect d e) (S : RawMatrixDecision.Rect e d) (k l : Nat)

def forkRun := compareAll (matrix P) (matrix Q)

theorem fork_spec :
    match forkRun P Q with
    | none => ¬ Aperiodic (matrix P) ∧ ¬ Aperiodic (matrix Q)
    | some b => (Aperiodic (matrix P) ∨ Aperiodic (matrix Q)) ∧
        (b = true ↔ Topology.Conjugate (matrix P) (matrix Q)) ∧
        (b = true ↔ RawMatrixDecision.SSE P Q) := by
  have h := compare_spec (matrix P) (matrix Q)
  unfold forkRun
  cases t : compareAll (matrix P) (matrix Q) <;> rw [t] at h
  · exact h
  · exact ⟨h.1,h.2.trans AllSFT.conjugate_iff.symm,h.2.trans RawMatrixDecision.sse_iff.symm⟩

def forkMarked : Option Bool :=
  if hasWait (prune (matrix P)).M then
    if h : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l) then some (realizes ⟨_,_,k,l,h⟩)
    else none
  else none

theorem forkMarked_spec :
    match forkMarked P Q R S k l with
    | none => ¬ (Aperiodic (matrix P) ∧ SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l))
    | some b => Aperiodic (matrix P) ∧
        ∃ a : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l),
        (b = true ↔ ∃ F : BlockIso (matrix P) (matrix Q), canonical F = a.iso.act) ∧
        (b = true ↔ ∃ N, ∀ i j, N ≤ i → N ≤ j →
          PairedProduct (matrix P) (matrix Q) ((matrix R).thenM ((matrix Q).pow i))
            ((matrix S).thenM ((matrix P).pow j)) (k+l+i+j)) := by
  unfold forkMarked
  by_cases x : hasWait (prune (matrix P)).M = true
  · rw [if_pos x]
    have p : Aperiodic (matrix P) := (prune_components _).mp x
    by_cases u : SE (matrix P) (matrix Q) (matrix R) (matrix S) (k+l)
    · rw [dif_pos u]
      refine ⟨p,u,realizes_iff p _,?_⟩
      rw [realizes_iff p,realizes_iff_path]
      exact PairedProduct.eventual u
    · rw [dif_neg u]; exact fun m => u m.2
  · rw [if_neg x]; exact fun m => x ((prune_components _).mpr m.1)

#print axioms forkRun
#print axioms fork_spec
#print axioms forkMarked
#print axioms forkMarked_spec
#print axioms dimension_range
end SFTDimension.Shear

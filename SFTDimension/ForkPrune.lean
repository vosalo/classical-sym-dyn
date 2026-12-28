import SFTDimension.ForkPruneStep
import SFTDimension.ForkPreserve

/-! Recursive elimination of all vertices on no cycle. The two
rectangular factors transported through the recursion come from one
actual chain. Acyclic graphs reduce to the zero-size matrix. -/
namespace SFTDimension.Shear
open Bipartite Components
variable {d : Nat}

structure Reduced (A : Mat d d) where
  n : Nat
  M : Mat n n
  forward : Mat d n
  reverse : Mat n d
  lag : Nat
  pair : PairedProduct A M forward reverse lag
  chain : Strong A M
  recurrent : ∀ i, Reach M i i
  cofinite : (∀ i, ∃ t, ∀ k ≥ t, 0 < mult (M.pow k) i i) ↔
    (∀ i, Reach A i i → ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i)

private def finish {n l : Nat} {A : Mat d d} {M : Mat n n}
    {R : Mat d n} {S : Mat n d} (a : PairedProduct A M R S l) (r : ∀ i, Reach M i i) :
    Reduced A where
  n := n
  M := M
  forward := R
  reverse := S
  lag := l
  pair := a
  chain := a.forget.strong
  recurrent := r
  cofinite := ⟨fun h => wait_preserved a.forget.strong.symm (fun i _ => h i),
    fun h i => wait_preserved a.forget.strong h i (r i)⟩

def prune {d : Nat} (A : Mat d d) : Reduced A :=
  match h : (List.finRange d).find? (fun i => decide (¬ Reach A i i)) with
  | none => finish (.nil A) (by
      intro i
      have e := List.find?_eq_none.mp h i (List.mem_finRange _)
      simpa using e)
  | some v =>
    let next := prune ((pruneRight A v).thenM (pruneLeft A v))
    let bad : ¬ Reach A v v := of_decide_eq_true (List.find?_some (p:=fun i => decide (¬ Reach A i i)) h)
    finish ((prune_pair bad).append next.pair) next.recurrent
termination_by d
decreasing_by exact kept_lt _

theorem prune_spec (A : Mat d d) :
    hasWait (prune A).M = true ↔ (∀ i, Reach A i i → ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i) :=
  hasWait_iff.trans (prune A).cofinite

theorem recurrent_wait_iff (A : Mat d d) :
    (∀ i, Reach A i i → ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i) ↔
      ∀ C : Component A, Primitive C.matrix := by
  constructor
  · intro w C
    let c := Combine.cyclic C.irreducible
    apply c.primitive_iff_period_one.mpr
    let i := c.origin
    obtain ⟨t,h⟩ := w (C.members.get i)
      (Component.internal (C.members.get_mem i) (C.members.get_mem i))
    have a := c.divides ((reach_component C i i t).mpr (h t (by omega)))
    have b := c.divides ((reach_component C i i (t+1)).mpr (h (t+1) (by omega)))
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right a).mpr b)
  · intro p i h
    let C := Component.atVertex h
    have m : i ∈ C.members := mem_vertices.mpr ⟨h,h⟩
    obtain ⟨v,hv⟩ := List.get_of_mem m
    obtain ⟨t,_,h⟩ := BridgeGrowth.powers_positive (p C)
    refine ⟨t,fun k le => ?_⟩
    have a := (reach_component C v v k).mp (h k le v v)
    rwa [hv] at a

theorem prune_components (A : Mat d d) :
    hasWait (prune A).M = true ↔ ∀ C : Component A, Primitive C.matrix :=
  (prune_spec A).trans (recurrent_wait_iff A)

#print axioms prune_components
#print axioms prune
#print axioms prune_spec
end SFTDimension.Shear

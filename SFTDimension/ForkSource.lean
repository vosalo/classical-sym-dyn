import SFTDimension.ForkSplit

/-! Exact recognition of cofinite return times by component restriction. -/
namespace SFTDimension.Shear
open Bipartite BridgeGrowth Components LoopTransfer VertexRelabel
variable {d r : Nat} {A : Mat d d}

theorem wait_back (a : Names r d) (w : ∀ i, ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i) :
    ∀ i, ∃ t, ∀ k ≥ t, 0 < mult ((back a A).pow k) i i := by
  intro i
  obtain ⟨t,h⟩ := w (a.sigma i)
  exact ⟨t, fun k l => by rw [pow_back,read_back]; exact h k l⟩

theorem reach_component (C : Component A) (i j : Fin C.members.length) (n : Nat) :
    Cyclic.Reach C.matrix i j n ↔ Cyclic.Reach A (C.members.get i) (C.members.get j) n := by
  induction n generalizing j with
  | zero =>
    constructor
    · intro h
      rw [h.eq_zero]; exact .zero _ _
    · intro h
      rw [C.get_injective h.eq_zero]; exact .zero _ _
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨u,v,z⟩ := h.split
      apply ((ih u).mp v).add
      change 0 < mult C.matrix u j at z
      rwa [C.mult_matrix] at z
    · intro h
      obtain ⟨u,v,z⟩ := h.split
      have inside : u ∈ C.members := by
        have left : Reach A (C.members.get i) u := by
          by_cases b : n = 0
          · subst n
            rw [←v.eq_zero]
            exact Component.internal (C.members.get_mem i) (C.members.get_mem i)
          exact v.route (by omega)
        have right := (z.route (by decide)).trans
          (Component.internal (C.members.get_mem j) (C.members.get_mem i))
        rw [Component.based (C.members.get_mem i)]
        exact mem_vertices.mpr ⟨left,right⟩
      obtain ⟨t,rfl⟩ := List.get_of_mem inside
      apply ((ih t).mpr v).add
      change 0 < mult C.matrix t j
      rw [C.mult_matrix]
      exact z

theorem wait_components :
    (∀ i, ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i) ↔
      (∀ i, Reach A i i) ∧ ∀ C : Component A, Primitive C.matrix := by
  constructor
  · intro w
    constructor
    · intro i
      obtain ⟨t,h⟩ := w i
      exact (show Cyclic.Reach A i i (t+1) from h _ (by omega)).route (by omega)
    intro C
    let c := Combine.cyclic C.irreducible
    apply c.primitive_iff_period_one.mpr
    let i := c.origin
    obtain ⟨t,h⟩ := w (C.members.get i)
    have a := c.divides ((reach_component C i i t).mpr (h t (by omega)))
    have b := c.divides ((reach_component C i i (t+1)).mpr (h (t+1) (by omega)))
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right a).mpr b)
  · rintro ⟨w,p⟩ i
    let C := Component.atVertex (w i)
    have m : i ∈ C.members := mem_vertices.mpr ⟨w i,w i⟩
    obtain ⟨v,hv⟩ := List.get_of_mem m
    obtain ⟨t,_,h⟩ := powers_positive (p C)
    refine ⟨t,fun k le => ?_⟩
    have a := (reach_component C v v k).mp (h k le v v)
    rwa [hv] at a

def hasWait (A : Mat d d) : Bool :=
  decide (∀ i, Reach A i i) && (Component.all A).all fun C => isPrimitive C.matrix

theorem hasWait_iff : hasWait A = true ↔ ∀ i, ∃ t, ∀ k ≥ t, 0 < mult (A.pow k) i i := by
  rw [wait_components,hasWait,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact and_congr_right (fun _ =>
    ⟨fun h C => isPrimitive_iff.mp (h C C.mem_all),fun h C _ => isPrimitive_iff.mpr (h C)⟩)

#print axioms hasWait
#print axioms hasWait_iff
#print axioms wait_back
end SFTDimension.Shear

import SFTDimension.PairFull

/-! The row and column supports of a prescribed forward product give a
full product on the corresponding principal endpoint submatrices. -/
namespace SFTDimension.ExactPair
open Bipartite BridgeTransport MultiBridgeImage ArithMixDescent
variable {d e k f g : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}
  {u : Fin f → Fin d} {v : Fin g → Fin e}

theorem sub_assoc (R : Mat d e) (u : Fin f → Fin d) (v : Fin g → Fin e) :
    sub u id (sub id v R) = sub u v R := by
  apply (matrix_eq _ _).mp
  simp [at_sub]

theorem sub_assoc' (R : Mat d e) (u : Fin f → Fin d) (v : Fin g → Fin e) :
    sub id v (sub u id R) = sub u v R := by
  apply (matrix_eq _ _).mp
  simp [at_sub]

theorem Listing.covers {X : Zone d} (p : Listing X u) (i : Fin d)
    (hi : X.src i ∧ X.dst i) : ∃ t, u t = i := by
  let δ (j : Fin d) : Nat := if j = i then 1 else 0
  have pos : 0 < ((List.finRange d).map δ).sum :=
    Nat.sum_pos_iff_exists_pos.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,by simp [δ]⟩
  have off : ∀ a, ¬ (X.src a ∧ X.dst a) → δ a = 0 := by
    intro a h
    exact if_neg (by rintro rfl; exact h hi)
  rw [← p.total δ off] at pos
  obtain ⟨x,hx,z⟩ := Nat.sum_pos_iff_exists_pos.mp pos
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  by_cases eq : u t = i
  · exact ⟨t,eq⟩
  · simp [δ,eq] at z

theorem full_core (h : PairedProduct A B R S k)
    (p : Listing ⟨fun _ => True, fun i => ∃ j, 0 < mult R i j⟩ u)
    (q : Listing ⟨fun i => ∃ j, 0 < mult R j i, fun _ => True⟩ v) :
    Full (sub u v R) ∧ Product (sub u u A) (sub v v B) (sub u v R) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨j,r⟩ := p.dst i
    obtain ⟨t,rfl⟩ := q.covers j ⟨⟨_,r⟩,trivial⟩
    exact ⟨t,by rw [at_sub]; exact r⟩
  · intro j
    obtain ⟨i,r⟩ := q.src j
    obtain ⟨t,rfl⟩ := p.covers i ⟨trivial,⟨_,r⟩⟩
    exact ⟨t,by rw [at_sub]; exact r⟩
  have ar : A.thenM R = R.thenM B := Mat.ext (funext h.se.forward)
  refine (restrict_both (h.padL 1) (Nat.succ_pos _) ?_ ?_ ?_ ?_ p q).forget
  · intro i j a
    refine ⟨fun _ => trivial,?_⟩
    rintro ⟨l,r⟩
    have m := then_pos a r
    rw [ar] at m
    obtain ⟨z,t,_⟩ := split_pos m
    exact ⟨z,t⟩
  · intro i j b
    refine ⟨?_,fun _ => trivial⟩
    rintro ⟨l,r⟩
    have m := then_pos r b
    rw [← ar] at m
    obtain ⟨z,_,t⟩ := split_pos m
    exact ⟨z,t⟩
  · exact fun i j r => ⟨fun _ => ⟨i,r⟩,fun _ => ⟨j,r⟩⟩
  · exact fun _ _ _ => ⟨fun _ => trivial,fun _ => trivial⟩

#print axioms full_core
end SFTDimension.ExactPair

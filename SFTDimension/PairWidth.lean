import SFTDimension.TotalBounds

/-! Four rectangular products pay for all the active intermediate vertices
and all the individual factor entries. -/
namespace SFTDimension.ExactPair
open Bipartite ArithMixReduce
variable {d e f : Nat} {U : Mat d f} {V : Mat f d} {G : Mat f e} {H : Mat e f}

def Active (U : Mat d f) (V : Mat f d) (G : Mat f e) (H : Mat e f) :=
  ∀ t, ((∃ i, 0 < mult U i t) ∨ (∃ j, 0 < mult H j t)) ∧
       ((∃ i, 0 < mult V t i) ∨ (∃ j, 0 < mult G t j))

def mass (M : Mat d e) : Nat :=
  ((List.finRange d).map (fun i => ((List.finRange e).map (mult M i)).sum)).sum

private theorem one_le {α : Type} (l : List α) (w : α → Nat) (i : α) (hi : i ∈ l) :
    w i ≤ (l.map w).sum := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|a
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih a) (Nat.le_add_left _ _)

theorem le_mass (M : Mat d e) (i j) : mult M i j ≤ mass M := by
  unfold mass
  exact Nat.le_trans (one_le _ (mult M i) j (List.mem_finRange _))
    (one_le _ (fun k => ((List.finRange e).map (mult M k)).sum) i (List.mem_finRange _))

private theorem first_le {i : Fin d} {j : Fin e} {t : Fin f} (h : 0 < mult G t j) :
    mult U i t ≤ mass (U.thenM G) :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ h) (Nat.le_trans (term_le _ _ _ _ _) (le_mass _ _ _))

private theorem second_le {i : Fin d} {j : Fin e} {t : Fin f} (h : 0 < mult U i t) :
    mult G t j ≤ mass (U.thenM G) :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ h) (Nat.le_trans (term_le _ _ _ _ _) (le_mass _ _ _))

private def middleList (U : Mat d f) (G : Mat f e) : List (Fin f) :=
  (List.finRange d).flatMap fun i => (List.finRange e).flatMap fun j =>
    (tiles U G i j).map (fun a => a.left.dst)

private theorem middleLength (U : Mat d f) (G : Mat f e) :
    (middleList U G).length = mass (U.thenM G) := by
  simp only [middleList,List.length_flatMap,List.length_map,tiles_size rfl,mass]

private theorem occurs {t : Fin f} (h : ∃ i, 0 < mult U i t) (k : ∃ j, 0 < mult G t j) :
    t ∈ middleList U G := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,g⟩ := k
  let w : Tile U G := ⟨⟨i,t,⟨0,u⟩⟩,⟨t,j,⟨0,g⟩⟩,rfl⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨w,in_tiles.mpr ⟨rfl,rfl⟩,rfl⟩⟩⟩

private theorem length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sublist : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sublist
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

theorem bounds (h : Active U V G H) :
    let b := mass (U.thenM V) + mass (U.thenM G) + mass (H.thenM V) + mass (H.thenM G)
    f ≤ b ∧ (∀ i j, mult U i j ≤ b) ∧ (∀ i j, mult V i j ≤ b) ∧
      (∀ i j, mult G i j ≤ b) ∧ (∀ i j, mult H i j ≤ b) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · let l := middleList U V ++ middleList U G ++ middleList H V ++ middleList H G
    have nd : (List.finRange f).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_iff_getElem]
      simp
      intros
      omega
    have sub : List.finRange f ⊆ l := by
      intro t _
      simp only [l,List.mem_append]
      obtain ⟨u|g,v|w⟩ := h t
      · exact .inl (.inl (.inl (occurs u v)))
      · exact .inl (.inl (.inr (occurs u w)))
      · exact .inl (.inr (occurs g v))
      · exact .inr (occurs g w)
    simpa only [l,List.length_append,List.length_finRange,middleLength] using
      length_le_of_subset nd sub
  · intro i t
    rcases (h t).2 with ⟨j,v⟩|⟨j,g⟩
    · have := first_le (U:=U) (i:=i) v; omega
    · have := first_le (U:=U) (i:=i) g; omega
  · intro t j
    rcases (h t).1 with ⟨i,u⟩|⟨i,g⟩
    · have := second_le (G:=V) (j:=j) u; omega
    · have := second_le (G:=V) (j:=j) g; omega
  · intro t j
    rcases (h t).1 with ⟨i,u⟩|⟨i,g⟩
    · have := second_le (G:=G) (j:=j) u; omega
    · have := second_le (G:=G) (j:=j) g; omega
  · intro i t
    rcases (h t).2 with ⟨j,v⟩|⟨j,g⟩
    · have := first_le (U:=H) (i:=i) v; omega
    · have := first_le (U:=H) (i:=i) g; omega

theorem width_of_support (hu : ∀ t, ∃ i, 0 < mult U i t) (hg : ∀ t, ∃ j, 0 < mult G t j) :
    f ≤ mass (U.thenM G) := by
  have nd : (List.finRange f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  have sub : List.finRange f ⊆ middleList U G := fun t _ => occurs (hu t) (hg t)
  simpa only [List.length_finRange,middleLength] using length_le_of_subset nd sub

#print axioms bounds
end SFTDimension.ExactPair

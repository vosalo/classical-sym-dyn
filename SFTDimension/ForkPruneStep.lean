import SFTDimension.ForkSource

/-! Eliminating one vertex on no cycle by an elementary factorization.
Use the predecessor ideal of the deleted vertex, excluding that vertex,
and advance the other rows. -/
namespace SFTDimension.Shear
open Bipartite Components Signed
variable {d : Nat} {A : Mat d d} {v : Fin d}

private theorem fin_unique (d : Nat) : (List.finRange d).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

private theorem sum_at {a : Fin d} {f : Fin d → Nat} (l : List (Fin d)) (h : l.Nodup)
    (z : ∀ i, i ≠ a → f i = 0) :
    (l.map f).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨u,w⟩ := List.nodup_cons.mp h
    by_cases b : i = a
    · subst i
      rw [List.map_cons,List.sum_cons,ih w]
      simp [u]
    · rw [List.map_cons,List.sum_cons,ih w,z _ b]
      simp [Ne.symm b]

private theorem at_fin (f : Fin d → Nat) (a : Fin d) (z : ∀ i, i ≠ a → f i = 0) :
    ((List.finRange d).map f).sum = f a := by
  rw [sum_at _ (fin_unique _) z,if_pos (List.mem_finRange _)]

def kept (v : Fin d) := (List.finRange d).erase v

theorem kept_lt (v : Fin d) : (kept v).length < d := by
  unfold kept
  rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  have := v.isLt
  omega

private theorem inject {i j : Fin (kept v).length} (h : (kept v).get i = (kept v).get j) :
    i = j := by
  have nd : (kept v).Nodup := List.Nodup.sublist List.erase_sublist (fin_unique _)
  have t := List.pairwise_iff_getElem.mp nd
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with u | u | u
  · exact (t _ _ i.isLt j.isLt u h).elim
  · exact u
  · exact (t _ _ j.isLt i.isLt u h.symm).elim

private theorem kept_in {i : Fin d} (h : i ≠ v) : ∃ t, (kept v).get t = i :=
  List.get_of_mem ((List.mem_erase_of_ne h).mpr (List.mem_finRange _))

def pruneLeft (A : Mat d d) (v : Fin d) : Mat d (kept v).length :=
  matrix fun i t =>
    if Reach A i v then (if i = (kept v).get t then 1 else 0) else mult A i ((kept v).get t)

def pruneRight (A : Mat d d) (v : Fin d) : Mat (kept v).length d :=
  matrix fun t j =>
    if Reach A ((kept v).get t) v then mult A ((kept v).get t) j
    else (if (kept v).get t = j then 1 else 0)

theorem prune_eq (acyclic : ¬ Reach A v v) : (pruneLeft A v).thenM (pruneRight A v) = A := by
  apply AllSFT.by_mult
  intro i j
  rw [mul_sum]
  simp only [pruneLeft,pruneRight,mult_matrix]
  by_cases a : Reach A i v
  · obtain ⟨t,ht⟩ := kept_in (v:=v) (i:=i) (by intro h; subst i; contradiction)
    rw [at_fin _ t]
    · simp [-List.get_eq_getElem,ht,a]
    intro u ne
    have d : i ≠ (kept v).get u := fun h => ne (inject (h.symm.trans ht.symm))
    simp [-List.get_eq_getElem,a,d]
  have z (u) (h : Reach A u v) : mult A i u = 0 :=
    Nat.eq_zero_of_not_pos fun g => a ((show Reach A i u from Route.edge g).trans h)
  by_cases b : j = v
  · subst j
    have eq : mult A i v = 0 := Nat.eq_zero_of_not_pos fun h => a (Route.edge h)
    rw [eq]
    have zero (u : Fin (kept v).length) : (kept v).get u ≠ v := by
      intro h
      have m := (kept v).get_mem u
      rw [h] at m
      exact (fin_unique _).not_mem_erase m
    suffices h : ∀ (f : Fin (kept v).length → Nat), (∀ u, f u = 0) → ((List.finRange _).map f).sum = 0 by
      apply h
      intro u
      by_cases k : Reach A ((kept v).get u) v
      · simp [-List.get_eq_getElem,a,k,z _ k]
      · simp [-List.get_eq_getElem,a,k,zero u]
    intro f h
    induction List.finRange (kept v).length with
    | nil => rfl
    | cons u l ih => simp only [List.map_cons,List.sum_cons,ih,h,Nat.add_zero]
  obtain ⟨t,ht⟩ := kept_in b
  rw [at_fin _ t]
  · by_cases k : Reach A j v
    · simp [-List.get_eq_getElem,a,ht,k,z _ k]
    · simp [-List.get_eq_getElem,a,ht,k]
  intro u ne
  have d : (kept v).get u ≠ j := fun h => ne (inject (h.trans ht.symm))
  by_cases k : Reach A ((kept v).get u) v
  · simp [-List.get_eq_getElem,a,k,z _ k]
  · simp [-List.get_eq_getElem,a,k,d]

theorem prune_pair (acyclic : ¬ Reach A v v) :
    PairedProduct A ((pruneRight A v).thenM (pruneLeft A v)) (pruneLeft A v) (pruneRight A v) 1 :=
  .edge (elementary_of_factors _ _ (prune_eq acyclic) rfl)

#print axioms prune_pair
end SFTDimension.Shear

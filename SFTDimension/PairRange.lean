import SFTDimension.PairFinal

/-! Compare the exact frontier to the time-one action, including the
effect of splitting a fixed total delay in different ways. -/
namespace SFTDimension.ExactPair
open Signed.Effective PlaqueAction PreparedActualExistence PeriodicAction
variable {d e : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e} {S : Mat e d}

theorem realized (v : Data A B) :
    frontier v ≠ [] ↔ ∃ F : BlockIso A B, canonical F = v.iso.act := by
  rw [←Shear.Recur.Total.marked_iff,marked_padded_iff]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,p⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨i,j,(frontier_iff.mp p).1⟩
  · rintro ⟨i,j,t⟩ eq
    obtain ⟨x,y,h,_⟩ := (frontier_spec v i j).mp t
    rw [eq] at h
    contradiction

theorem primitive_criterion (pa : Primitive A) (pb : Primitive B) (v : Data A B) :
    frontier v ≠ [] ↔ Signed.Compatible v.iso :=
  (realized v).trans (ExactRange.canonical_range pa pb v.iso)

theorem all_periods (pa : Primitive A) (pb : Primitive B)
    (s : TwoVertex.FullSupply A) (v : Data A B) : frontier v ≠ [] :=
  (realized v).mpr (ExactRange.every_map pa pb s v.iso)

theorem split_delay {k l m n : Nat} (h : SE A B R S (k+l)) (g : SE A B R S (m+n))
    (eq : k+l = m+n) (i j : Nat) :
    (i,j) ∈ frontier ⟨R,S,k,l,h⟩ ↔ (i,j) ∈ frontier ⟨R,S,m,n,g⟩ := by
  rw [frontier_iff,frontier_iff]
  simp only [Minimal,Padded,eq]

theorem actual_split {k l m n : Nat} (h : SE A B R S (k+l)) (g : SE A B R S (m+n))
    (eq : k+l = m+n) :
    (∃ F : BlockIso A B, canonical F = h.iso.act) ↔
      ∃ F : BlockIso A B, canonical F = g.iso.act := by
  refine (realized (A:=A) (B:=B) ⟨R,S,k,l,h⟩).symm.trans (Iff.trans ?_ (realized (A:=A) (B:=B) ⟨R,S,m,n,g⟩))
  constructor
  · intro u y
    obtain ⟨⟨i,j⟩,a⟩ := List.exists_mem_of_ne_nil _ u
    have := (split_delay h g eq i j).mp a
    rw [y] at this
    contradiction
  · intro u y
    obtain ⟨⟨i,j⟩,a⟩ := List.exists_mem_of_ne_nil _ u
    have := (split_delay h g eq i j).mpr a
    rw [y] at this
    contradiction

#print axioms realized
#print axioms primitive_criterion
#print axioms all_periods
#print axioms split_delay
#print axioms actual_split
end SFTDimension.ExactPair

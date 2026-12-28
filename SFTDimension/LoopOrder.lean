import SFTDimension.LoopSupport

namespace SFTDimension.LoopTransfer
open Bridge Bipartite MultiBridgeImage ArithMixReduce
def Below {d : Nat} (P : Mat d d) (i j : Fin d) : Prop := ∃ k, 0 < mult (P.pow k) i j

variable {d : Nat} {P : Mat d d} {i j t : Fin d}

theorem Below.refl (P : Mat d d) (i : Fin d) : Below P i i := ⟨0,by simp [mult,unitVec]⟩

theorem Below.trans (a : Below P i j) (b : Below P j t) : Below P i t := by
  obtain ⟨m,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨m+r,?_⟩
  rw [show P.pow (m+r) = (P.pow m).thenM (P.pow r) from Mat.ext (funext (P.pow_add m r))]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos u v) (term_le (P.pow m) (P.pow r) i j t)

theorem restrict_below (P : Mat d d) (X : Mat d 1) (i j : Fin d) :
    Below (upper P X (Mat.id 1)) (i.castAdd 1) (j.castAdd 1) ↔ Below P i j := by
  simp only [Below,power_upper,BridgeDecompose.tl]

theorem spread_below {X T : Mat d 1} (lp : ∀ i, 0 < mult P i i)
    (hs : ∀ i, 0 < mult T i 0 → Below (upper P X (Mat.id 1)) (i.castAdd 1) (Fin.last d)) :
    ∃ n : Nat, ∀ m, n ≤ m → ∀ i, 0 < mult ((P.pow m).thenM T) i 0 →
      0 < mult ((P.pow m).thenM X) i 0 := by
  obtain ⟨n,t⟩ := spread_saturated lp X
  refine ⟨n,?_⟩
  intro m le i a
  obtain ⟨v,u,g⟩ := split_pos a
  obtain ⟨k,z⟩ := hs v g
  rw [power_upper,show Fin.last d = (0:Fin 1).natAdd d by apply Fin.ext; simp,BridgeDecompose.tr] at z
  obtain ⟨r,b⟩ := bridge_reachable z
  apply t m le i
  refine ⟨m+r,?_⟩
  rw [show P.pow (m+r) = (P.pow m).thenM (P.pow r) from Mat.ext (funext (P.pow_add m r))]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos u b)
    (term_le (P.pow m) ((P.pow r).thenM X) i v 0)

theorem below_iff (P : Mat d d) (i j : Fin d) : Below P i j ↔ i = j ∨ Components.Reach P i j := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      left
      by_cases eq : i = j
      · exact eq
      simp [mult,unitVec,eq] at h
    | succ k => exact .inr (positive_power_reach (by omega) h)
  · rintro (rfl|r)
    · exact Below.refl _ _
    obtain ⟨k,_,h⟩ := r.pow
    exact ⟨k,h⟩

instance (P : Mat d d) (i j : Fin d) : Decidable (Below P i j) :=
  decidable_of_iff _ (below_iff P i j).symm

#print axioms below_iff
#print axioms spread_below
end SFTDimension.LoopTransfer

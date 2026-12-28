import SFTDimension.PairCompress

/-! A finite list of intermediate states for a fixed forward rectangle.
The suffix G is enumerated before C, so its product with B gives an
entry bound for C even when the reverse rectangle is unspecified. -/
namespace SFTDimension.ExactPair
open Bipartite ArithMixDescent ArithMixReduce ArithMixMod

structure State (e : Nat) where
  f : Nat
  C : Mat f f
  G : Mat f e

def states {e : Nat} (B : Mat e e) (b : Nat) : List (State e) :=
  (List.range (b+1)).flatMap fun f =>
    (candidates (b+1) f e).flatMap fun G =>
      (candidates (cap (G.thenM B)+1) f f).map fun C => ⟨f,C,G⟩

theorem in_states {d e f : Nat} {U : Mat d f} {C : Mat f f} {G : Mat f e}
    {B : Mat e e} {b : Nat} (h : mass (U.thenM G) ≤ b)
    (hu : ∀ t, ∃ i, 0 < mult U i t) (hg : ∀ t, ∃ j, 0 < mult G t j)
    (eq : C.thenM G = G.thenM B) : (⟨f,C,G⟩ : State e) ∈ states B b := by
  have hf := Nat.le_trans (width_of_support hu hg) h
  have g : ∀ t j, mult G t j ≤ b := by
    intro t j
    obtain ⟨i,u⟩ := hu t
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ u)
      (Nat.le_trans (term_le U G i t j) (Nat.le_trans (le_mass _ _ _) h))
  have c : ∀ i t, mult C i t ≤ cap (G.thenM B) := by
    intro i t
    obtain ⟨j,p⟩ := hg t
    rw [←eq]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ p)
      (Nat.le_trans (term_le C G i t j) (le_cap _ _ _))
  exact List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (Nat.lt_succ_of_le hf),
    List.mem_flatMap.mpr ⟨G,mem_box g,List.mem_map.mpr ⟨C,mem_box c,rfl⟩⟩⟩

#print axioms in_states
end SFTDimension.ExactPair

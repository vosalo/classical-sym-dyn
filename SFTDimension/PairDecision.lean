import SFTDimension.PairCompress

/-! Exact length with exact products, allowing arbitrary intermediate dimensions. -/
namespace SFTDimension.ExactPair
open Bipartite ArithMixDescent ArithMixReduce ArithMixMod

local instance {d e : Nat} (M N : Mat d e) : Decidable (M=N) :=
  decidable_of_iff (∀ i j, mult M i j = mult N i j) (matrix_eq M N)

def test : Nat → {d e : Nat} → Mat d d → Mat e e → Mat d e → Mat e d → Bool
  | 0,_,_,A,B,R,S => PairedProduct.base A B R S 0
  | 1,_,_,A,B,R,S => PairedProduct.base A B R S 1
  | k+2,d,e,A,B,R,S =>
    let b := limit A B R S (k+1)
    (List.range (b+1)).any fun f =>
    (candidates (b+1) d f).any fun U =>
    (candidates (b+1) f d).any fun V =>
    (candidates (b+1) f e).any fun G =>
    (candidates (b+1) e f).any fun H =>
      decide (U.thenM V = A ∧ U.thenM G = R ∧ H.thenM V = S) &&
        test (k+1) (V.thenM U) B G H

theorem test_iff (k : Nat) {d e : Nat} (A : Mat d d) (B : Mat e e) (R : Mat d e) (S : Mat e d) :
    test k A B R S = true ↔ PairedProduct A B R S k := by
  induction k generalizing d e with
  | zero =>
    rw [test]
    refine ⟨PairedProduct.base_sound,fun h => ?_⟩
    cases strip h with
    | nil => simp [PairedProduct.base]
  | succ k ih =>
    cases k with
    | zero =>
      rw [test]
      refine ⟨PairedProduct.base_sound,fun h => ?_⟩
      by_cases eq : d=e
      · subst e; simp [PairedProduct.base,h.se]
      · simp [PairedProduct.base,eq,h.se]
    | succ k =>
      rw [test]
      simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_iff,ih]
      constructor
      · rintro ⟨f,_,U,_,V,_,G,_,H,_,⟨rfl,rfl,rfl⟩,t⟩
        have w := (PairedProduct.edge (elementary_of_factors U V rfl rfl)).append t
        rwa [Nat.add_comm 1] at w
      · intro w
        obtain ⟨f,U,V,G,H,h,u,v,g,j,a,r,s,t⟩ := bounded_peel w
        exact ⟨f,h,U,u,V,v,G,g,H,j,⟨a,r,s⟩,t⟩

#print axioms test_iff
end SFTDimension.ExactPair

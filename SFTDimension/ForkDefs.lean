import SFTDimension.ShearRight

namespace SFTDimension.Shear
open Bipartite
variable {d e : Nat}

def Hits (b : Fin e → Bool) (X : Mat d e) (G : Mat e e) :=
  ∀ j, b j = true → ∃ n i, 0 < mult (X.thenM (G.pow n)) i j

def RelFixed (b : Fin e → Bool) (G : Mat e e) (j : Fin e) :=
  ∀ i, b i = true → mult G i j = if i=j then 1 else 0

def RichOn (b : Fin e → Bool) (G : Mat e e) :=
  ∀ V : Mat 1 e, Hits b V G → ∀ M : Nat, ∃ n, ∀ k ≥ n, ∀ i j, b j = true →
    M ≤ mult (V.thenM (G.pow k)) i j ∨ (RelFixed b G j ∧ 0 < mult (V.thenM (G.pow k)) i j)

end SFTDimension.Shear

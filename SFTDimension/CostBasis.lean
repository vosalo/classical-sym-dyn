import SFTDimension.SignedTriangle
import SFTDimension.KeptCost
import SFTDimension.TriangularKeep

/-!
Two identities for signed costs. Commuting factors may be transported
through a split injection. A unitriangular first factor and a triangular
second factor have zero cost for any common filtration.
-/
namespace SFTDimension.Signed
open Bipartite
variable {m d n : Nat} {F G : ZMat d d}

/-- Only the inner cancellation is needed. The complementary summand
in the larger presentation may have any dimension. -/
theorem cost_split (B : ZMat m d) (C : ZMat d m)
    (h : ∀ x, B (C x) = x) (c : ∀ x, G (F x) = F (G x)) (hn : 0 < n) :
    cost ((B.mul F).mul C) ((B.mul G).mul C) n = cost F G n := by
  have ab : C.mul ((B.mul G).mul C) = G.mul C := by
    apply ZMat.ext; funext x
    change C (G (B (C x))) = C (G x)
    rw [h]
  have bc : ((B.mul G).mul C).mul (B.mul F) = B.mul (F.mul G) := by
    apply ZMat.ext; funext x
    change F (B (C (G (B x)))) = G (F (B x))
    rw [h,c]
  have cb : (G.mul C).mul B = G := ZMat.ext (funext fun x => h (G x))
  have id : C.mul B = integral (Mat.id d) := ZMat.ext (funext h)
  have zero := triangle C B (F.mul G) hn
  rw [id,identity _ hn] at zero
  have cancel :
      (cost B (F.mul (G.mul C)) n + cost C (B.mul (F.mul G)) n) % n = 0 := by
    rw [Nat.add_comm]
    exact zero.symm
  rw [triangle _ _ _ hn,ab,bc,triangle B F _ hn,cb,Nat.mod_add_mod,
    Nat.add_right_comm,← Nat.mod_add_mod,cancel,Nat.zero_add,Nat.mod_eq_of_lt (cost_bound _ _ hn)]

theorem cost_basis (B : ZMat m d) (C : ZMat d m)
    (h : ∀ x, B (C x) = x) (g : ∀ x, C (B x) = x)
    (c : ∀ x, G (F x) = F (G x)) (hn : 0 < n) :
    cost ((B.mul F).mul C) ((B.mul G).mul C) n = cost F G n :=
  by have _ := g; exact cost_split B C h c hn

/-- Keep the diagonal blocks literally equal to identity when lifting
the first factor. This avoids any lower bound on the residue modulus. -/
theorem cost_triangular (f : Fin d → Nat)
    (hf : ∀ i j, f j ≤ f i → F.entry i j = unitVec i j)
    (hg : ∀ i j, f j < f i → G.entry i j = 0) (hn : 0 < n) : cost F G n = 0 := by
  let U := matrix (fun i j => if f j ≤ f i then mult (Mat.id d) i j else mult (reduce n F) i j)
  let V := reduce n G
  have lift : Cong n F (integral U) := by
    intro i j
    simp only [integral_entry,U,mult_matrix]
    split
    next t =>
      rw [hf i j t,mult_cast]
      rfl
    next => simpa only [integral_entry] using reduce_spec n F i j
  have first : ∀ i j, 0 < mult U i j → f i ≤ f j := by
    intro i j pos
    by_cases h : f i ≤ f j
    · exact h
    have ne : i ≠ j := by intro e; subst j; exact h (Nat.le_refl _)
    simp only [U,mult_matrix,if_pos (show f j ≤ f i by omega)] at pos
    simp [mult,Mat.id,unitVec,ne] at pos
  have second : ∀ i j, 0 < mult V i j → f i ≤ f j := by
    intro i j pos
    by_cases h : f i ≤ f j
    · exact h
    simp [V,reduce,hg i j (by omega)] at pos
  have same : ∀ i j, f i = f j → mult U i j = mult (Mat.id d) i j := by
    intro i j eq
    simp only [U,mult_matrix,if_pos (Nat.le_of_eq eq.symm)]
  obtain ⟨E,D,all⟩ := triangular_keep f first second same
  rw [cost_lift lift (reduce_spec n G) hn (Nat.le_refl n),← kept_cost E D all hn,
    ← cost_integral _ _ hn,identity _ hn]

end SFTDimension.Signed

namespace SFTDimension.Signed
variable {d n : Nat}

/-- Delete strictly off-diagonal blocks of a pair of simultaneously upper
triangular integral matrices. Their signed sign–gyration cost is unchanged,
whether or not the blocks themselves are nonnegative or invertible. -/
theorem cost_diagonal (f : Fin d → Nat) (F G F₀ G₀ : ZMat d d)
    (hf : ∀ i j, f j < f i → F.entry i j = 0)
    (hg : ∀ i j, f j < f i → G.entry i j = 0)
    (df : ∀ i j, F₀.entry i j = if f i = f j then F.entry i j else 0)
    (dg : ∀ i j, G₀.entry i j = if f i = f j then G.entry i j else 0)
    (hn : 0 < n) : cost F G n = cost F₀ G₀ n := by
  let U := reduce n F
  let V := reduce n G
  have first : ∀ i j, 0 < Bipartite.mult U i j → f i ≤ f j := by
    intro i j pos
    by_cases h : f i ≤ f j
    · exact h
    simp [U,reduce,hf i j (by omega)] at pos
  have second : ∀ i j, 0 < Bipartite.mult V i j → f i ≤ f j := by
    intro i j pos
    by_cases h : f i ≤ f j
    · exact h
    simp [V,reduce,hg i j (by omega)] at pos
  obtain ⟨E,D,all⟩ := triangular_diagonal_keep f first second
  have cf : Cong n F₀ (integral (diagonalPart f U)) := by
    intro i j
    rw [df,integral_entry,diagonalPart,mult_matrix]
    split
    · simpa only [integral_entry] using reduce_spec n F i j
    · simp
  have cg : Cong n G₀ (integral (diagonalPart f V)) := by
    intro i j
    rw [dg,integral_entry,diagonalPart,mult_matrix]
    split
    · simpa only [integral_entry] using reduce_spec n G i j
    · simp
  rw [cost_lift (reduce_spec n F) (reduce_spec n G) hn (Nat.le_refl n),
    cost_lift cf cg hn (Nat.le_refl n)]
  exact (kept_cost E D all hn).symm

end SFTDimension.Signed

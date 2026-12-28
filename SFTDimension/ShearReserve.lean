import SFTDimension.ShearPrimitive
namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite BridgeSum
variable {d e r f : Nat} {P : Mat d d} {G : Mat e e} {X Y Z : Mat d e}
  {T S : ZMat d e}

theorem Balanced.comp (h : Balanced P G X Y T) (k : Balanced P G Y Z S) :
    Balanced P G X Z (zadd T S) := by
  intro x j
  simp only [zadd,G.add]; have := h x j; have := k x j; omega

theorem Balanced.rev (h : Balanced P G X Y T) :
    Balanced P G Y X (zneg T) := by
  intro x j
  simp only [zneg,G.neg]; have := h x j; omega

theorem Moves.balance (a : Moves P G X Y T) : Balanced P G X Y T := by
  induction a with
  | refl => intro x j; simp [zero,integral]
  | plus C D => intro x j; simp only [Bridge.plus,Mat.thenM,integral]; omega
  | symm _ ih => exact ih.rev
  | trans _ _ i j => exact i.comp j

theorem correction {X' Y' : Mat d e} {L R : ZMat d e}
    (h : Balanced P G X Y T) (a : Moves P G X X' L) (b : Moves P G Y Y' R)
    (run : ∀ F, Balanced P G X' Y' F → Moves P G X' Y' F) : Moves P G X Y T := by
  have t := (a.trans (run _ ((a.balance.rev.comp h).comp b.balance))).trans b.symm
  have eq : zadd (zadd L (zadd (zadd (zneg L) T) R)) (zneg R) = T := by
    apply ZMat.ext; funext x j; simp only [zadd,zneg]; omega
  rwa [eq] at t

def CanFill (P : Mat d d) (G : Mat e e) (X : Mat d e) :=
  ∀ M : Nat, ∃ n, ∀ k ≥ n, ∃ Z T, Moves P G ((P.pow k).thenM X) Z T ∧
    ∀ i j, M ≤ mult Z i j

theorem prepare (x : CanFill P G X) (y : CanFill P G Y) (h : Balanced P G X Y T) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  obtain ⟨M,go⟩ := Shear.thick P G
  obtain ⟨n,a⟩ := x M.toNat
  obtain ⟨m,b⟩ := y M.toNat
  have conv (V : Mat d e) (he : ∀ i j, M.toNat ≤ mult V i j) (j : Idx d e) : M ≤ val V j := by
    have := Int.ofNat_le.mpr (he j.1 j.2)
    rw [mult_cast] at this
    unfold val; omega
  obtain ⟨_,_,u,hu⟩ := a (n+m) (by omega)
  obtain ⟨_,_,v,hv⟩ := b (n+m) (by omega)
  exact unleft h (n+m) (correction (h.left _) u v (fun F w =>
    go _ _ F w (conv _ hu) (conv _ hv))).attains

theorem remainder (h : ∀ i j, mult X i j ≤ mult Y i j) :
    ∃ C, Y = plus X C := by
  let C := matrix fun i j => mult Y i j - mult X i j
  refine ⟨C,AllSFT.by_mult ?_⟩
  intro i j
  rw [← Int.ofNat_inj,mult_cast,mult_cast]
  change Y (unitVec i) j = X (unitVec i) j + C (unitVec i) j
  rw [← mult_cast,← mult_cast,← mult_cast,show mult C i j = _ from mult_matrix _ i j]
  have := h i j
  omega

theorem larger (C : Mat d e) (i j) : mult X i j ≤ mult (plus X C) i j := by
  rw [← Int.ofNat_le, mult_cast,mult_cast]
  change X (unitVec i) j ≤ X (unitVec i) j + C (unitVec i) j
  rw [←mult_cast,←mult_cast]; omega

end SFTDimension.Shear

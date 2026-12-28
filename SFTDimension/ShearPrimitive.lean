import SFTDimension.ShearCut
import SFTDimension.ShearTube
namespace SFTDimension.Shear
open Bridge Signed FlagTriangle BridgeGrowth Bipartite BridgeSum
variable {d e r f : Nat} {P : Mat d d} {X Y : Mat d e} {G : Mat e e} {T : ZMat d e}

def Fills (P : Mat d d) (G : Mat e e) (X : Mat d e) :=
  ∀ M : Nat, ∃ n, ∀ k ≥ n, ∀ i j, M ≤ mult (spread P G k X) i j

theorem filled (x : Fills P G X) (y : Fills P G Y) (h : Balanced P G X Y T) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  obtain ⟨M,go⟩ := Shear.thick P G
  obtain ⟨n,a⟩ := x M.toNat
  obtain ⟨m,b⟩ := y M.toNat
  have conv (V : Mat d e) (he : ∀ i j, M.toNat ≤ mult V i j) (j : Idx d e) : M ≤ val V j := by
    have := Int.ofNat_le.mpr (he j.1 j.2)
    rw [mult_cast] at this
    unfold val; omega
  apply unspread h (n+m) (n+m)
  exact go _ _ _ ((h.left _).right _) (conv _ (a _ (by omega))) (conv _ (b _ (by omega)))

theorem primitive (p : Primitive P) (g : Primitive G)
    (x : PositiveEntry X) (y : PositiveEntry Y) (h : Balanced P G X Y T) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  by_cases a : Branching P ∨ Branching G
  · exact filled (growth p g a x) (growth p g a y) h
  obtain ⟨rfl,rfl⟩ := no_branching p (fun u => a (.inl u))
  obtain ⟨rfl,rfl⟩ := no_branching g (fun u => a (.inr u))
  have eq : Y = X := by
    apply Mat.ext; funext v i
    have m := h v i
    simp only [Mat.id] at m
    omega
  subst Y
  exact (one_token x T).attains

variable {Q : Mat r r} {H : Mat f f} {Z : Mat r e} {W : Mat d f} {L : ZMat (d+f) (r+e)}

/-- A signed intertwiner with no assumed inverse. -/
theorem signed_iff (p : Primitive P) (h : Primitive H) (q : Primitive Q)
    (g : Primitive G) (x : PositiveEntry W) (y : PositiveEntry Z)
    (tr : Tri L) (fw : ∀ v, L (upper P W H v) = upper Q Z G (L v)) :
    Attains (upper P W H) (upper Q Z G) L ↔ Attains P Q (src L) ∧ Attains H G (dst L) := by
  refine ⟨restricted p h q g y tr,fun ⟨a,b⟩ => cut tr fw a b ?_⟩
  intro _ D E u v _ _ bal
  exact primitive p g (BridgeProducts.positive_right h v x) (BridgeProducts.positive_left q u y) bal

#print axioms signed_iff
end SFTDimension.Shear

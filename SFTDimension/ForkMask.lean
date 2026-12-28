import SFTDimension.ForkFill

/-! Exact signed gluing along the columns reachable from a given source.
Incoming edges from outside these columns are allowed. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeTransport BridgeGrowth Signed
variable {d e : Nat} {b : Fin e → Bool} {P : Mat d d} {G : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

theorem limited_of_mult (sx : ∀ i j, b j = false → mult X i j = 0) :
    Limited b (integral X) := by
  intro i j h
  change X (unitVec i) j = _
  rw [←mult_cast,sx i j h]; rfl

theorem mask_transfer (p : Primitive P) (cl : Closed b G) (g : RichOn b G)
    (x : Hits b X G) (y : Hits b Y G) (s : ∀ i j, b j = false → T.entry i j = 0)
    (h : Balanced P G X Y T) (sx : ∀ i j, b j = false → mult X i j = 0)
    (sy : ∀ i j, b j = false → mult Y i j = 0) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  by_cases br : Branching P
  · exact filledOn cl p br x y s h (limited_of_mult sx) (limited_of_mult sy)
  obtain ⟨rfl,rfl⟩ := no_branching p br
  obtain ⟨B,go⟩ := thin_moves cl
  obtain ⟨m,a⟩ := g X x B
  obtain ⟨n,c⟩ := g Y y B
  exact unright h (m+n) (go _ _ _ (a _ (by omega)) (c _ (by omega))
    (Limited.pow s cl _) (h.right _)).attains

#print axioms mask_transfer
end SFTDimension.Shear

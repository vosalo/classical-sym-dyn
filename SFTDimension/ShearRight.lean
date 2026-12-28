import SFTDimension.ShearMasked
import SFTDimension.ShearRooted
import SFTDimension.ShearRightGrowth

/-! A singleton source can spread to the right if every reachable
column grows, except possibly fixed columns. Each exception carries
at least one token, and the consuming and producing units coincide. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeGrowth BridgeSum Signed
variable {d e : Nat} {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e}

def Rich (G : Mat e e) := ∀ V : Mat 1 e, Rooted (Mat.id 1) V G →
    ∀ M : Nat, ∃ n, ∀ k ≥ n, ∀ i j, M ≤ mult (V.thenM (G.pow k)) i j ∨
      (FixedColumn G j ∧ 0 < mult (V.thenM (G.pow k)) i j)

theorem rich_primitive (g : Primitive G) : Rich G := by
  intro V a M
  by_cases b : Branching G
  · obtain ⟨l,w⟩ := powers_large g b M
    let u : Fin e := ⟨0,g.1⟩
    obtain ⟨t,i,h⟩ := a u
    refine ⟨t+l,?_⟩
    intro k hk r j
    rw [show r=i by omega]
    have eq : V.thenM (G.pow k) = (V.thenM (G.pow t)).thenM (G.pow (k-t)) := by
      apply Mat.ext; funext x
      change G.pow k (V x) = G.pow (k-t) (G.pow t (V x))
      rw [←Mat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [eq]
    exact .inl (Nat.le_trans (Nat.le_trans (w (k-t) (by omega) u j) (Nat.le_mul_of_pos_left _ h))
      (via _ _ i u j))
  obtain ⟨rfl,rfl⟩ := no_branching g b
  have pow (n) : (Mat.id 1).pow n = Mat.id 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Mat.pow,ih,times_id]
  refine ⟨0,fun k _ i j => Or.inr ⟨fun _ => rfl,?_⟩⟩
  obtain ⟨t,r,h⟩ := a j
  rw [pow k,show i=r by omega]; rwa [pow t] at h

theorem fixed_arc {j : Idx 1 e} (a : FixedColumn G j.2) :
    Arc (Mat.id 1) G (fun _ => true) j j j := by
  intro i
  simp only [masked,if_true,id_times]
  have eq : val ((unit i).thenM G) j = val (unit i) j := a _
  rw [eq,val_unit]; by_cases h : j=i
  · subst i; simp
  · simp [h, Ne.symm h]

private theorem fixed_moves
    (G : Mat e e) :
    ∃ B : Nat, ∀ (X Y : Mat 1 e) (T : ZMat 1 e),
      (∀ i j, B ≤ mult X i j ∨ (FixedColumn G j ∧ 0 < mult X i j)) →
      (∀ i j, B ≤ mult Y i j ∨ (FixedColumn G j ∧ 0 < mult Y i j)) →
      Balanced (Mat.id 1) G X Y T → Moves (Mat.id 1) G X Y T := by
  obtain ⟨M,go⟩ := masked_moves (Mat.id 1) G
  refine ⟨M.toNat+1,?_⟩
  intro X Y T hx hy h
  let E := fun i j : Idx 1 e => i=j ∧ FixedColumn G j.2
  let w := fun _ j : Idx 1 e => val X j
  have pos (j : Idx 1 e) : 0 < val X j := by
    have := hx j.1 j.2
    unfold val; rw [←mult_cast]; omega
  apply go X Y T (fun _ => true) (fun j => ¬ FixedColumn G j.2) E w
    (by intro i h; contradiction) h
  · intro j hj
    have a := (hx j.1 j.2).resolve_right (fun k => hj k.1)
    have b := (hy j.1 j.2).resolve_right (fun k => hj k.1)
    unfold val; rw [←mult_cast,←mult_cast]; omega
  · intro j hj
    have a := Classical.byContradiction hj
    exact .inr ⟨j,j,⟨rfl,a⟩,rfl,fixed_arc a⟩
  · rintro a c ⟨rfl,hc⟩
    exact ⟨_,rfl,fixed_arc hc⟩
  · refine ⟨0,?_⟩
    intro i k z
    cases z with
    | start => exact Nat.le_refl _
    | extend _ _ e => exact False.elim (Int.ne_of_gt (pos _) e)

theorem rich_transfer (p : Primitive P) (g : Rich G)
    (x : Rooted P X G) (y : Rooted P Y G) (h : Balanced P G X Y T) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  by_cases b : Branching P
  · exact prepare (x.fill p b) (y.fill p b) h
  obtain ⟨rfl,rfl⟩ := no_branching p b
  obtain ⟨B,go⟩ := fixed_moves G
  obtain ⟨m,a⟩ := g X x B
  obtain ⟨n,c⟩ := g Y y B
  exact unright h (m+n) (go _ _ _ (a _ (by omega)) (c _ (by omega)) (h.right _)).attains

#print axioms rich_transfer
#print axioms rich_primitive
end SFTDimension.Shear

import SFTDimension.BridgeTail

namespace SFTDimension.Shear.Watch
open Bridge Signed Bipartite BridgeGrowth Components

theorem row_ext {e : Nat} {T S : ZMat 1 e} (h : T (unitVec 0) = S (unitVec 0)) :
    T = S := by
  have eq : T.entry = S.entry := by
    funext i
    rw [show i = 0 by omega]
    exact h
  exact T.expand.symm.trans ((congrArg ZMat.ofRows eq).trans S.expand)

theorem reserve {e : Nat} {G : Mat e e} {X Y : Mat 1 e} {T : ZMat 1 e}
    (g : ∀ i, Reach G i i) (bal : Balanced (Mat.id 1) G X Y T) :
    ∃ (Z : Mat 1 e) (u v : Vec e), (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      (∀ j, Z (unitVec 0) j = X (unitVec 0) j + G u j - u j) ∧
      (∀ j, Z (unitVec 0) j = Y (unitVec 0) j + G v j - v j) ∧
      (∀ j, T (unitVec 0) j = v j - u j) := by
  let t := T (unitVec 0)
  let l := 0 :: (List.finRange e).map (fun i => (t i).natAbs)
  let n := l.max (by simp [l]) + 1
  let u : Vec e := fun _ => n
  let v : Vec e := fun i => u i + t i
  have hv (i : Fin e) : 0 < v i := by
    have b : (t i).natAbs ≤ l.max (by simp [l]) :=
      List.le_max_of_mem (List.mem_cons_of_mem 0
        (List.mem_map (f:=fun a => (t a).natAbs) |>.mpr ⟨i,List.mem_finRange i,rfl⟩))
    unfold v u n
    omega
  let w : Vec e := fun j => X (unitVec 0) j + G u j - u j
  have hw (j : Fin e) : 0 ≤ w j := by
    obtain ⟨i,hi⟩ := MultiBridgeImage.reach_incoming (g j)
    let R : Mat 1 e := matrix (fun _ _ => n)
    have le := Nat.le_trans (Nat.le_mul_of_pos_right _ hi) (via R G 0 i j)
    have b := Int.ofNat_le.mpr le
    rw [mult_cast,mult_cast] at b
    have r : R (unitVec 0) = u := Mat.fromRows_unit _ _ _
    change R (unitVec 0) i ≤ G (R (unitVec 0)) j at b
    rw [r] at b
    have x := mult_cast X 0 j
    unfold w
    have eq : u i = u j := rfl
    omega
  refine ⟨Mat.fromRows (fun _ => w) (fun _ => hw),u,v,fun i => ?_,hv,?_,?_,?_⟩
  · unfold u n
    omega
  · intro j
    rw [Mat.fromRows_unit]
  · intro j
    rw [Mat.fromRows_unit,bal]
    change X (unitVec 0) j + G u j - u j =
      X (unitVec 0) j + t j - G t j + G (fun i => u i + t i) j - (u j + t j)
    rw [G.add]
    omega
  · intro j
    change t j = u j + t j - u j
    omega

end SFTDimension.Shear.Watch

import SFTDimension.BridgeTail

/-! A legal partial firing with strictly positive quotas and nonnegative
terminal stock cannot get stuck in the rooted case. No synchrony of
access paths, branching, or period hypothesis is needed. -/
namespace SFTDimension.Shear.Watch
open Bridge Signed Bipartite BridgeGrowth Components MultiBridgeImage BridgeTransport BridgeEnds
variable {e : Nat} {G : Mat e e} {X Y : Mat 1 e} {v u : Vec e} {i j : Fin e}

private theorem lower (a : Pos u) (b : 0 < mult G i j) : u i ≤ G u j := by
  let M := Mat.fromRows (d:=1) (fun _ => u) (fun _ => a)
  have w := Nat.le_trans (Nat.le_mul_of_pos_right (mult M 0 i) b) (via M G 0 i j)
  have q := Int.ofNat_le.mpr w
  rw [mult_cast,mult_cast] at q
  simpa only [M,Mat.thenM,Mat.fromRows_unit] using q

private theorem path_step {n : Nat} (h : 0 < mult (X.thenM (G.pow (n+1))) 0 j) :
    ∃ k, 0 < mult (X.thenM (G.pow n)) 0 k ∧ 0 < mult G k j :=
  split_pos (X:=X.thenM (G.pow n)) (Y:=G) h

private theorem vertex_pos (x : Rooted (Mat.id 1) X G) (pos : ∀ i, 0 < v i)
    (a : Pos u) (st : ∀ j, u j < v j → X (unitVec 0) j + G u j = u j) :
    ∀ j, 0 < u j := by
  intro j
  obtain ⟨n,i,w⟩ := x j
  rw [show i = 0 by omega] at w
  induction n generalizing j with
  | zero =>
    change 0 < mult X 0 j at w
    have r := mult_cast X 0 j
    have g := G.pos u a j
    by_cases b : u j < v j
    · have := st j b; omega
    · have := pos j; omega
  | succ n ih =>
    obtain ⟨k,c,b⟩ := path_step w
    have z := lower a b
    have r := ih k c
    have t := mult_cast X 0 j
    by_cases d : u j < v j
    · have := st j d; omega
    · have := pos j; omega

private theorem unique_in (a : ∀ i, 0 < u i) (b : 0 < mult G i j)
    (c : G u j ≤ u i) {k : Fin e} (w : 0 < mult G k j) : k = i := by
  by_cases d : k = i
  · exact d
  let t : Vec e := fun l => u l + -unitVec k l
  have p : Pos t := by
    intro l; have := a l; unfold t unitVec; split <;> omega
  have z := lower p b
  have h : t i = u i := by simp [t,unitVec,d]
  rw [h,show G t j = G u j + -G (unitVec k) j by unfold t; rw [G.add,G.neg]] at z
  have := mult_cast G k j
  omega

theorem unstuck (x : Rooted (Mat.id 1) X G) (pos : ∀ i, 0 < v i)
    (bal : ∀ j, Y (unitVec 0) j = X (unitVec 0) j + G v j - v j)
    (u : Vec e) (a : ∀ i, 0 ≤ u i) (le : ∀ i, u i ≤ v i)
    (_legal : ∀ j, u j ≤ X (unitVec 0) j + G u j)
    (st : ∀ j, u j < v j → X (unitVec 0) j + G u j = u j) : u = v := by
  have up := vertex_pos x pos a st
  let r : Vec e := fun i => v i + -u i
  have pr : Pos r := fun i => by have := le i; unfold r; omega
  have pred (j) (h : u j < v j) : ∃ k, u k < v k ∧ 0 < mult G k j := by
    let M := Mat.fromRows (d:=1) (fun _ => r) (fun _ => pr)
    have w : 0 < mult (M.thenM G) 0 j := by
      have m := mult_cast (M.thenM G) 0 j
      have q : M (unitVec 0) = r := Mat.fromRows_unit _ _ _
      change _ = G (M (unitVec 0)) j at m
      rw [q,show G r j = G v j + -G u j by unfold r; rw [G.add,G.neg]] at m
      have b := bal j
      have y := mult_cast Y 0 j
      have t := st j h
      omega
    obtain ⟨k,b,c⟩ := split_pos w
    have t := mult_cast M 0 k
    rw [show M (unitVec 0) = r from Mat.fromRows_unit _ _ _] at t
    change _ = v k + -u k at t
    exact ⟨k,by omega,c⟩
  have no (m : Nat) (j) (eq : (u j).toNat = m) (h : u j < v j) : False := by
    induction m using Nat.strongRecOn generalizing j with
    | ind m ih =>
      obtain ⟨n,i,w⟩ := x j
      rw [show i = 0 by omega] at w
      induction n generalizing j with
      | zero =>
        change 0 < mult X 0 j at w
        obtain ⟨k,hk,b⟩ := pred j h
        have g := lower a b
        have z := st j h
        have l := mult_cast X 0 j
        have q := up k
        exact ih (u k).toNat (by omega) k rfl hk
      | succ n recn =>
        obtain ⟨k,hk,b⟩ := pred j h
        have g := lower a b
        have z := st j h
        have l := mult_cast X 0 j
        have q := up k
        by_cases f : (u k).toNat < m
        · exact ih _ f k rfl hk
        obtain ⟨t,c,d⟩ := path_step w
        have ueq : u k = u j := by omega
        have tk := unique_in up b (by omega) d
        subst t
        exact recn k (by omega) hk c
  funext j
  have a1 := le j
  have a2 : ¬ u j < v j := no _ j rfl
  omega

#print axioms unstuck
end SFTDimension.Shear.Watch

import SFTDimension.BridgeTail

namespace SFTDimension.Shear.Watch
open Bridge Signed Bipartite BridgeGrowth

private theorem quota_lt {e : Nat} {f g : Fin e → Nat} (le : ∀ i, f i ≤ g i)
    {i : Fin e} (lt : f i < g i) (l : List (Fin e)) (mem : i ∈ l) :
    (l.map f).sum < (l.map g).sum := by
  have aux (s : List (Fin e)) :
      (s.map f).sum ≤ (s.map g).sum ∧ (i ∈ s → (s.map f).sum < (s.map g).sum) := by
    induction s with
    | nil => simp
    | cons j s ih =>
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      have := le j
      constructor
      · omega
      · rintro (rfl|h)
        · omega
        · have := ih.2 h; omega
  exact (aux l).2 mem

private theorem row_eq {e : Nat} {D E : Mat 1 e}
    (h : ∀ j, D (unitVec 0) j = E (unitVec 0) j) : D = E := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  rw [show i = 0 by omega]
  exact funext h

theorem fire {e : Nat} {G : Mat e e} {X Y : Mat 1 e} {v : Vec e}
    (pos : ∀ i, 0 < v i)
    (bal : ∀ j, Y (unitVec 0) j = X (unitVec 0) j + G v j - v j)
    (unstuck : ∀ u : Vec e, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) →
      (∀ j, u j ≤ X (unitVec 0) j + G u j) →
      (∀ j, u j < v j → X (unitVec 0) j + G u j = u j) → u = v) :
    ∃ T : ZMat 1 e, Moves (Mat.id 1) G X Y T ∧ T (unitVec 0) = fun j => -v j := by
  let left (u : Vec e) := ((List.finRange e).map (fun i => (v i - u i).toNat)).sum
  have go (n : Nat) (u : Vec e) (D : Mat 1 e) (T : ZMat 1 e)
      (hu : Pos u) (hv : ∀ j, u j ≤ v j) (hn : left u = n)
      (path : Moves (Mat.id 1) G X D T)
      (count : T (unitVec 0) = fun j => -u j)
      (state : ∀ j, D (unitVec 0) j = X (unitVec 0) j + G u j - u j) :
      ∃ S : ZMat 1 e, Moves (Mat.id 1) G X Y S ∧ S (unitVec 0) = fun j => -v j := by
    induction n using Nat.strongRecOn generalizing u D T with
    | ind n ih =>
      have nonneg := D.pos (unitVec 0) (by intro j; simp [unitVec]; split <;> omega)
      by_cases can : ∃ i, u i < v i ∧ 0 < D (unitVec 0) i
      · obtain ⟨i,hi,ok⟩ := can
        let w : Vec e := fun j => u j + unitVec i j
        have pu : Pos (unitVec i) := by intro j; unfold unitVec; split <;> omega
        have hw : Pos w := fun j => Int.add_nonneg (hu j) (pu j)
        have bound : ∀ j, w j ≤ v j := by
          intro j
          by_cases eq : i = j
          · subst j; simp [w,unitVec]; omega
          · simpa [w,unitVec,eq] using hv j
        have dec : left w < n := by
          rw [← hn]
          apply quota_lt (i:=i) _ _ _ (by simp)
          · intro j; dsimp [w]; have := pu j; omega
          · simp [w,unitVec]; omega
        let r : Vec e := fun j => D (unitVec 0) j - unitVec i j
        have pr : Pos r := by
          intro j
          by_cases eq : i = j
          · subst j; simp [r,unitVec]; omega
          · simpa [r,unitVec,eq] using nonneg j
        let C : Mat 1 e := Mat.fromRows (fun _ => r) (fun _ => pr)
        let U : Mat 1 e := Mat.fromRows (fun _ => unitVec i) (fun _ => pu)
        have c : C (unitVec 0) = r := Mat.fromRows_unit _ _ _
        have a : U (unitVec 0) = unitVec i := Mat.fromRows_unit _ _ _
        have src : plus C ((Mat.id 1).thenM U) = D := by
          apply row_eq
          intro j
          change C (unitVec 0) j + U (unitVec 0) j = _
          rw [c,a]; simp [r]
        have step := (Moves.plus (P:=Mat.id 1) (Q:=G) C U).symm
        rw [src] at step
        refine ih _ dec w _ _ hw bound rfl (path.trans step) ?_ ?_
        · funext j
          change T (unitVec 0) j + -U (unitVec 0) j = -w j
          rw [count,a]; dsimp [w]; omega
        · intro j
          change C (unitVec 0) j + G (U (unitVec 0)) j = _
          rw [c,a]; dsimp [r,w]; rw [G.add,state]; omega
      · have eq : u = v := by
          apply unstuck u hu hv
          · intro j; have := nonneg j; rw [state] at this; omega
          · intro j hj
            have z : ¬ 0 < D (unitVec 0) j := fun h => can ⟨j,hj,h⟩
            have := nonneg j
            rw [state] at z this; omega
        subst u
        have eqD : D = Y := row_eq fun j => (state j).trans (bal j).symm
        rw [eqD] at path
        exact ⟨T,path,count⟩
  refine go _ (fun _ => 0) X _ (fun _ => Int.le_refl _) (fun i => Int.le_of_lt (pos i))
    rfl (.refl X) ?_ ?_
  · funext j; change (0 : Int) = -0; omega
  · intro j; simp

end SFTDimension.Shear.Watch

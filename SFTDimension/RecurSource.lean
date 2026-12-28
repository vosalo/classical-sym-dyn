import SFTDimension.WatchFinal

/-! Extract an irreducible source block, allowing arbitrary return periods. -/
namespace SFTDimension.Shear.Recur
open Bridge Bipartite LoopTransfer VertexRelabel Components BridgeDecompose BridgeTransport
  BridgeEnds MultiBridgeImage

variable {d : Nat} {A : Mat d d}

/-- Keep a source candidate for the vertices seen so far. Replacing it by a
predecessor preserves the condition for all previously considered vertices. -/
private theorem candidate (A : Mat d d) (pos : 0 < d) (L : List (Fin d)) :
    ∃ v, ∀ i ∈ L, Reach A i v → Reach A v i := by
  induction L with
  | nil => exact ⟨⟨0,pos⟩,by simp⟩
  | cons j L ih =>
    obtain ⟨v,h⟩ := ih
    by_cases b : Reach A j v ∧ ¬ Reach A v j
    · refine ⟨j,?_⟩
      intro i hi r
      rcases List.mem_cons.mp hi with rfl | t
      · exact r
      · exact (b.2 ((h i t (r.trans b.1)).trans r)).elim
    · refine ⟨v,?_⟩
      intro i hi r
      rcases List.mem_cons.mp hi with rfl | t
      · exact Classical.byContradiction fun no => b ⟨r,no⟩
      · exact h i t r

theorem split_irr (pos : 0 < d) (x : ∀ i, Reach A i i) :
    ∃ (m n : Nat) (a : Names (m+n) d) (P : Mat m m) (X : Mat m n) (H : Mat n n),
      back a A = upper P X H ∧ Irreducible P := by
  obtain ⟨v,src⟩ := candidate A pos (List.finRange d)
  let p := fun i => decide (¬ Reach A i v)
  have cl : Closed p A := by
    intro i j h e
    exact decide_eq_true (fun t => of_decide_eq_true h ((show Reach A i j from Route.edge e).trans t))
  obtain ⟨m,n,a,P,X,H,eq,s⟩ := split_closed cl
  have reach (i : Fin m) : Reach A (a.sigma (i.castAdd n)) v := by
    simpa [p] using s (i.castAdd n)
  refine ⟨m,n,a,P,X,H,eq,?_,?_⟩
  · have side := s (a.rho v)
    rw [a.right] at side
    generalize a.rho v = i at side
    cases i using Fin.addCases with
    | left i => exact Nat.zero_lt_of_lt i.isLt
    | right i => simp [p,x v] at side
  · intro i j
    obtain ⟨k,hk,h⟩ := ((reach i).trans (src _ (List.mem_finRange _) (reach j))).pow
    have r : 0 < mult ((back a A).pow k) (i.castAdd n) (j.castAdd n) := by
      rwa [pow_back,read_back]
    rw [eq,power_upper,tl] at r
    exact positive_power_reach hk r

end SFTDimension.Shear.Recur

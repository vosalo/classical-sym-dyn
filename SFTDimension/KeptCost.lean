import SFTDimension.SignedLocal

/-!
Restricting to embedded presentations preserves both orbit statistics
when the source embedding keeps all representatives at the given period.
Only periods up to n are used for the sign–gyration value at n.
-/

namespace SFTDimension.Signed
open Periodic PeriodicAction OrbitCount Bipartite
variable {d e n : Nat} {R U : Mat d e} {S V : Mat e d}

/-- Equality before reducing phase sums and inversion counts modulo their
respective moduli. No hypothesis on the target representatives is needed. -/
theorem kept_stats {A A' : Mat d d} {B B' : Mat e e}
    (q : Bool) (F : BlockIso A B) (G : BlockIso A' B') (hn : 0 < n)
    (E : Embed A A') (D : Embed B B') (comm : ∀ x, G.act (E.point x) = D.point (F.act x))
    (h : ∀ i : Fin (count A' n), E.active n (representative A' n i) = true) :
    stats q (action F n) hn = stats q (action G n) hn := by
  let L : Arrow A' → List Nat := fun a => if E.keep a then [] else [0]
  let p : Test := fun _ => false
  have lab (a : Arrow A') : E.keep a = (L a).all p := by
    cases t : E.keep a <;> simp [L,t,p]
  have yes (i : Fin (count A' n)) : (support L n i).all p = true := by
    have act := h i
    simp only [support,List.all_flatMap,List.all_eq_true,List.mem_finRange,Embed.active,
      Embed.accepts,decide_eq_true_eq,lab,true_implies] at act ⊢
    exact act
  rw [stats_read q F G hn E D comm p L lab,stats_sum,read,terms,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro xy _
  simp [weight,yes]

theorem kept_cost_through (E : Embed R U) (D : Embed S V)
    (h : ∀ m : Nat, 0 < m → m ≤ n → ∀ i : Fin (count (U.thenM V) m),
      (E.prod D).active m (representative (U.thenM V) m i) = true)
    (hn : 0 < n) : posCost R S n = posCost U V n := by
  have hg : gyration (action (code R S) n) = gyration (action (code U V) n) :=
    congrArg (fun a => a % n)
      (kept_stats false _ _ hn _ _ (square E D) (h n hn (Nat.le_refl n)))
  have hc : carry (fun i => sign (action (code R S) i)) n =
      carry (fun i => sign (action (code U V) i)) n := by
    apply Relative.carry_below
    intro i hi hin
    have eq := kept_stats true _ _ hi _ _ (square E D) (h i hi (by omega))
    simp only [stats,↓reduceIte] at eq
    simp only [sign,hi,↓reduceDIte,oddSign,eq]
  unfold posCost sg
  rw [hg,hc]

theorem kept_cost (E : Embed R U) (D : Embed S V)
    (h : ∀ (m : Nat) (i : Fin (count (U.thenM V) m)),
      (E.prod D).active m (representative (U.thenM V) m i) = true)
    (hn : 0 < n) : posCost R S n = posCost U V n :=
  kept_cost_through E D (fun m _ _ => h m) hn

end SFTDimension.Signed

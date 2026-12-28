import SFTDimension.MultiBridgeImage
import SFTDimension.ArithMixReduce

/-! Eventual support for a transfer to a single terminal loop. -/
namespace SFTDimension.LoopTransfer
open Bridge Bipartite MultiBridgeImage ArithMixReduce
variable {d e : Nat} {P : Mat d d} {Q : Mat e e} {X T : Mat d 1}
    {Y : Mat e 1} {D : Mat d e} {S : Mat (e+1) (d+1)} {k : Nat}

theorem bridge_reachable {i : Fin d}
    (a : 0 < mult (bridgePower P X (Mat.id 1) k) i 0) :
    ∃ n : Nat, 0 < mult ((P.pow n).thenM X) i 0 := by
  induction k with
  | zero => simp [bridgePower,zero,mult] at a
  | succ k ih =>
    rw [bridgePower,times_id] at a
    by_cases c : 0 < mult ((P.pow k).thenM X) i 0
    · exact ⟨k,c⟩
    apply ih
    simp only [mult,plus] at a c ⊢
    omega

theorem transfer_reachable
    (h : SE (upper P X (Mat.id 1)) (upper Q Y (Mat.id 1)) (upper D T (Mat.id 1)) S k)
    (hs : 0 < mult S (Fin.last e) (Fin.last d))
    {i : Fin d} (a : 0 < mult T i 0) :
    ∃ n : Nat, 0 < mult ((P.pow n).thenM X) i 0 := by
  have eq : (upper D T (Mat.id 1)).thenM S = (upper P X (Mat.id 1)).pow k :=
    Mat.ext (funext h.rs)
  have l := term_le (upper D T (Mat.id 1)) S (i.castAdd 1)
    ((0:Fin 1).natAdd e) ((0:Fin 1).natAdd d)
  rw [BridgeDecompose.tr,eq,power_upper,BridgeDecompose.tr] at l
  have hd (m : Nat) : (0:Fin 1).natAdd m = Fin.last m := by
    apply Fin.ext
    simp
  rw [hd,hd] at l
  exact bridge_reachable (Nat.lt_of_lt_of_le (Nat.mul_pos a hs) l)

theorem spread_increasing (lp : ∀ i, 0 < mult P i i)
    {i : Fin d} {n m : Nat} (h : 0 < mult ((P.pow n).thenM X) i 0) (le : n ≤ m) :
    0 < mult ((P.pow m).thenM X) i 0 := by
  induction le with
  | refl => exact h
  | @step m _ ih =>
    have eq : P.thenM (P.pow m) = P.pow (m+1) := Mat.ext (funext (P.pow_turn m))
    rw [←eq]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (lp i) ih)
      (term_le P ((P.pow m).thenM X) i i 0)

theorem spread_saturated (lp : ∀ i, 0 < mult P i i) (X : Mat d 1) :
    ∃ n : Nat, ∀ m, n ≤ m → ∀ i, (∃ j, 0 < mult ((P.pow j).thenM X) i 0) →
      0 < mult ((P.pow m).thenM X) i 0 := by
  have aux (l : List (Fin d)) : ∃ n : Nat, ∀ m, n ≤ m → ∀ i ∈ l,
      (∃ j, 0 < mult ((P.pow j).thenM X) i 0) → 0 < mult ((P.pow m).thenM X) i 0 := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons i l ih =>
      obtain ⟨n,ok⟩ := ih
      by_cases c : ∃ j, 0 < mult ((P.pow j).thenM X) i 0
      · obtain ⟨j,hj⟩ := c
        refine ⟨max n j,?_⟩
        intro m le r mem z
        rcases List.mem_cons.mp mem with rfl|a
        · exact spread_increasing lp hj (by omega)
        exact ok _ (by omega) _ a z
      refine ⟨n,?_⟩
      intro m le r mem z
      rcases List.mem_cons.mp mem with rfl|a
      · exact (c z).elim
      exact ok _ le _ a z
  obtain ⟨n,t⟩ := aux (List.finRange d)
  exact ⟨n,fun m l i => t m l i (List.mem_finRange _)⟩

theorem spread_support (lp : ∀ i, 0 < mult P i i)
    (h : SE (upper P X (Mat.id 1)) (upper Q Y (Mat.id 1)) (upper D T (Mat.id 1)) S k)
    (hs : 0 < mult S (Fin.last e) (Fin.last d)) :
    ∃ n : Nat, ∀ m, n ≤ m → ∀ i, 0 < mult ((P.pow m).thenM T) i 0 →
      0 < mult ((P.pow m).thenM X) i 0 := by
  obtain ⟨n,t⟩ := spread_saturated lp X
  refine ⟨n,?_⟩
  intro m le i a
  obtain ⟨v,u,g⟩ := split_pos a
  obtain ⟨r,b⟩ := transfer_reachable h hs g
  apply t m le i
  refine ⟨m+r,?_⟩
  rw [show P.pow (m+r) = (P.pow m).thenM (P.pow r) from Mat.ext (funext (P.pow_add m r))]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos u b)
    (term_le (P.pow m) ((P.pow r).thenM X) i v 0)

#print axioms spread_support
end SFTDimension.LoopTransfer

import SFTDimension.ForkThin

/-! Distribute the reserve on reachable columns while preserving the
support of the signed transfer used in the preparation. -/
namespace SFTDimension.Shear
open Bipartite Bridge BridgeTransport BridgeGrowth BridgeSum Signed
variable {d e : Nat} {b : Fin e → Bool} {P : Mat d d} {G : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

theorem limited_copies (s : Limited b (integral X)) (n : Nat) :
    Limited b (integral (copies n X)) := by
  induction n with
  | zero => intro i j _; rfl
  | succ n ih => exact ih.sum s

theorem distributeOn (P : Mat d d) (G : Mat e e) (V : Mat d e) (n : Nat)
    (cl : Closed b G) (s : Limited b (integral V)) :
    ∃ Z T, Limited b T ∧ Moves P G ((P.pow n).thenM (copies (n+1) V)) Z T ∧
      ∀ k ≤ n, ∀ i j, mult (((P.pow (n-k)).thenM V).thenM (G.pow k)) i j ≤ mult Z i j := by
  induction n generalizing V with
  | zero =>
    rw [copies,copies,zero_left]
    refine ⟨_,_,(by intro i j _; rfl),Moves.refl _,?_⟩
    intro k hk i j
    rw [show k=0 by omega]
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨Z,T,u,a,b⟩ := ih (V.thenM G) (s.right cl)
    let W := (P.pow n).thenM (copies (n+1) V)
    let C := (P.pow (n+1)).thenM V
    have move := (Moves.plus (P:=P) (Q:=G) (zero d e) W).symm
    rw [zero_left,zero_left] at move
    have eq1 : P.thenM W = (P.pow (n+1)).thenM (copies (n+1) V) := by
      apply Mat.ext
      funext x
      simp only [W, Mat.thenM, Mat.pow_turn, Mat.pow_succ]
    have eq2 : W.thenM G = (P.pow n).thenM (copies (n+1) (V.thenM G)) := by
      rw [← copies_right]; rfl
    rw [eq1,eq2] at move
    have path := (move.trans a).extra C
    have split : (P.pow (n+1)).thenM (copies (n+1+1) V) =
        plus ((P.pow (n+1)).thenM (copies (n+1) V)) C := rfl
    rw [split]
    have w : Limited _ (integral W) := (limited_copies s (n+1)).left (integral (P.pow n))
    refine ⟨_,_,w.opp.sum u,path,?_⟩
    intro k hk i j
    rw [mult_sum]
    cases k with
    | zero => exact Nat.le_add_left _ _
    | succ k =>
      have t := b k (by omega) i j
      have eq : (((P.pow (n+1-(k+1))).thenM V).thenM (G.pow (k+1))) =
          (((P.pow (n-k)).thenM (V.thenM G)).thenM (G.pow k)) := by
        rw [Nat.succ_sub_succ_eq_sub]
        apply Mat.ext
        funext x
        simp only [Mat.thenM,Mat.pow_turn,Mat.pow_succ]
      rw [eq]
      exact Nat.le_trans t (Nat.le_add_right _ _)

theorem Hits.fill (x : Hits b X G) (p : Primitive P) (br : Branching P)
    (cl : Closed b G) (s : Limited b (integral X)) :
    ∀ M : Nat, ∃ n, ∀ k ≥ n, ∃ Z T, Limited b T ∧ Moves P G ((P.pow k).thenM X) Z T ∧
       ∀ i j, b j = true → M ≤ mult Z i j := by
  intro M
  obtain ⟨l,u⟩ := powers_large p br M
  obtain ⟨n,k⟩ := uniform_fin (P:=fun j t => b j = true → ∃ a i, a + l ≤ t ∧ 0 < mult (X.thenM (G.pow a)) i j)
    (fun j => by
      cases u : b j with
      | false => exact ⟨0,fun _ _ h => Bool.noConfusion (u.symm.trans h)⟩
      | true =>
        obtain ⟨a,i,h⟩ := x j u
        exact ⟨a+l,fun t ht _ => ⟨a,i,ht,h⟩⟩)
  obtain ⟨Z,T,z,s,high⟩ := distributeOn P G X n cl s
  obtain ⟨m,w⟩ := powers_large p br (n+1)
  refine ⟨m+n,?_⟩
  intro t ht
  have le (i j) : mult (copies (n+1) X) i j ≤ mult ((P.pow (t-n)).thenM X) i j := by
    rw [copies_mult]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (w (t-n) (by omega) i i)) (via _ _ i i j)
  obtain ⟨C,c⟩ := remainder le
  have eq : (P.pow t).thenM X =
      plus ((P.pow n).thenM (copies (n+1) X)) ((P.pow n).thenM C) := by
    have e : (P.pow t).thenM X = (P.pow n).thenM ((P.pow (t-n)).thenM X) := by
      apply Mat.ext; funext v
      change X (P.pow t v) = X (P.pow (t-n) (P.pow n v))
      rw [←P.pow_add,Nat.add_sub_of_le (by omega)]
    rw [e,c]; rfl
  rw [eq]
  refine ⟨_,_,z,s.extra _,?_⟩
  intro i j hj
  obtain ⟨a,v,ha,hv⟩ := k n (Nat.le_refl _) j hj
  apply Nat.le_trans _ (larger _ i j)
  apply Nat.le_trans _ (high a (by omega) i j)
  exact Nat.le_trans (Nat.le_trans (u (n-a) (by omega) i v) (Nat.le_mul_of_pos_right _ hv))
    (via (P.pow (n-a)) (X.thenM (G.pow a)) i v j)

theorem filledOn (cl : Closed b G) (p : Primitive P) (br : Branching P)
    (x : Hits b X G) (y : Hits b Y G) (s : Limited b T)
    (h : Balanced P G X Y T) (sx : Limited b (integral X)) (sy : Limited b (integral Y)) :
    Attains (upper P X G) (upper P Y G) (U T) := by
  obtain ⟨M,go⟩ := masked_moves P G
  obtain ⟨n,a⟩ := x.fill p br cl sx M.toNat
  obtain ⟨m,c⟩ := y.fill p br cl sy M.toNat
  obtain ⟨X',L,sl,u,hu⟩ := a (n+m) (by omega)
  obtain ⟨Y',R,sr,v,hv⟩ := c (n+m) (by omega)
  let F := zadd (zadd (zneg L) ((integral (P.pow (n+m))).mul T)) R
  have sf : Limited b F := (sl.opp.sum (s.left _)).sum sr
  have mid : Moves P G X' Y' F := by
    apply go X' Y' F (active b) (fun j => b j.2 = true) (fun _ _ => False) (fun _ _ => 0)
      (fun i z => sf i.1 i.2 z) ((u.balance.rev.comp (h.left (n+m))).comp v.balance)
    · intro j hj
      have := Int.ofNat_le.mpr (hu j.1 j.2 hj)
      have := Int.ofNat_le.mpr (hv j.1 j.2 hj)
      unfold val; rw [←mult_cast,←mult_cast]; omega
    · intro j hj
      exact .inl (silent_outside cl (Bool.eq_false_iff.mpr hj))
    · intro i j h; contradiction
    · exact ⟨0,fun i k z => by cases z with
                               | start => exact Nat.le_refl _
                               | extend _ edge _ => contradiction⟩
  have t := (u.trans mid).trans v.symm
  have eq : zadd (zadd L F) (zneg R) = (integral (P.pow (n+m))).mul T := by
    apply ZMat.ext; funext x j; simp only [F,zadd,zneg]; omega
  rw [eq] at t
  exact unleft h (n+m) t.attains

#print axioms filledOn
end SFTDimension.Shear

import SFTDimension.RecurMask

/-! Masked signed moves after a common power of the source and their
transport by a rectangular intertwiner. -/
namespace SFTDimension.Shear.Recur
open Bipartite Bridge BridgeTransport BridgeGrowth BridgeSum Signed Components
variable {d e : Nat} {b : Fin e → Bool} {P : Mat d d} {G : Mat e e}
  {X Y : Mat d e} {T : ZMat d e}

theorem left_moves {m : Nat} {L : Mat m m} {C : Mat m d}
    (h : L.thenM C = C.thenM P) (a : Moves P G X Y T) :
    Moves L G (C.thenM X) (C.thenM Y) ((integral C).mul T) := by
  induction a with
  | refl => exact .refl _
  | plus D W =>
    have eq : L.thenM (C.thenM W) = C.thenM (P.thenM W) :=
      congrArg (fun M : Mat m d => M.thenM W) h
    have step := Moves.plus (P:=L) (Q:=G) (C.thenM D) (C.thenM W)
    rw [eq] at step
    exact step
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem spread_moves (p : Primitive P) (cl : Closed b G) (g : ∀ i, Reach G i i)
    (x : Hits b X G) (y : Hits b Y G) (s : ∀ i j, b j = false → T.entry i j = 0)
    (h : Balanced P G X Y T) (sx : ∀ i j, b j = false → mult X i j = 0)
    (sy : ∀ i j, b j = false → mult Y i j = 0) :
    ∃ n : Nat, Moves P G ((P.pow n).thenM X) ((P.pow n).thenM Y)
      ((integral (P.pow n)).mul T) := by
  by_cases br : Branching P
  · obtain ⟨M,go⟩ := masked_moves P G
    obtain ⟨n,a⟩ := x.fill p br cl (limited_of_mult sx) M.toNat
    obtain ⟨m,c⟩ := y.fill p br cl (limited_of_mult sy) M.toNat
    obtain ⟨X',L,sl,u,hu⟩ := a (n+m) (by omega)
    obtain ⟨Y',R,sr,v,hv⟩ := c (n+m) (by omega)
    let F := zadd (zadd (zneg L) ((integral (P.pow (n+m))).mul T)) R
    have sf : Limited b F := (sl.opp.sum (Limited.left s _)).sum sr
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
    exact ⟨n+m,t⟩
  obtain ⟨rfl,rfl⟩ := no_branching p br
  exact ⟨0,singleton_on cl g x y s h sx sy⟩

#print axioms left_moves
#print axioms spread_moves
end SFTDimension.Shear.Recur

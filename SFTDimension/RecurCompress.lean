import SFTDimension.RecurPhase
import SFTDimension.RecurTelescoping

namespace SFTDimension.Shear.Recur
open Bridge Signed MultiBridgeImage
variable {d e p : Nat} {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e}

def cost (c : Layers P p) (W : Mat d e) (G : Mat e e) : Nat → ZMat d e
  | 0 => integral (zero d e)
  | n+1 => zadd ((cost c W G n).mul (integral G))
      (phi P (integral ((gate c (n+1)).thenM W)) G (n+1))

private theorem push_moves (h : Moves P G X Y T) :
    Moves P G (X.thenM G) (Y.thenM G) (T.mul (integral G)) := by
  induction h with
  | refl => exact (show Moves P G _ _ (integral ((zero d e).thenM G)) by
      rw [zero_times]; exact .refl _)
  | plus C D =>
    rw [distribute_right,distribute_right]
    exact .plus _ (D.thenM G)
  | symm _ ih =>
    have eq (R : ZMat d e) : (zneg R).mul (integral G) = zneg (R.mul (integral G)) :=
      ZMat.ext (funext fun x => funext (G.neg _))
    rw [eq]; exact ih.symm
  | trans _ _ ih jh =>
    have eq (R S : ZMat d e) : (zadd R S).mul (integral G) =
        zadd (R.mul (integral G)) (S.mul (integral G)) :=
      ZMat.ext (funext fun x => funext (G.add _ _))
    rw [eq]; exact ih.trans jh

private theorem combine_moves {V W : Mat d e} {S : ZMat d e}
    (a : Moves P G X Y T) (b : Moves P G V W S) :
    Moves P G (plus X V) (plus W Y) (zadd T S) := by
  have h := a.extra V
  rw [commute_plus Y V] at h
  exact h.trans (b.extra Y)

theorem compress (c : Layers P p) (W : Mat d e) (G : Mat e e) (n : Nat) (h : n < p) :
    Moves P G (((below c (n+1)).thenM W).thenM (G.pow n))
      ((gate c 0).thenM (bridgePower P W G (n+1))) (cost c W G n) := by
  induction n with
  | zero =>
    rw [below_one,bridgePower,bridgePower,zero_times,zero_right]
    exact .refl _
  | succ n ih =>
    have r := combine_moves (push_moves (ih (by omega))) (slide P G ((gate c (n+1)).thenM W) (n+1))
    rw [below_next c h,distribute_right,distribute_right,bridgePower]
    change Moves P G _ (plus (((gate c 0).thenM (P.pow (n+1))).thenM W)
      (((gate c 0).thenM (bridgePower P W G (n+1))).thenM G)) _
    rw [gate_power]
    exact r

theorem cost_eq (c : Layers P p) (a : Balanced P G X Y T) (n : Nat) (h : n < p)
    (x : Vec d) (j : Fin e) :
    G.pow n (T (below c (n+1) x)) j + cost c Y G n x j =
      cost c X G n x j + (G.pow n (T (gate c 0 x)) j +
        phi P ((integral ((gate c n).thenM P)).mul T) G n x j) := by
  induction n generalizing j with
  | zero =>
    rw [below_one]
    simp [phi,cost,integral,zero]
  | succ n ih =>
    have r := congrArg (fun v => G v j) (funext (ih (by omega)))
    dsimp only at r
    rw [G.add,G.add,G.add,gate_step] at r
    have z := telescope a (gate c (n+1)) n x j
    rw [below_next c h]
    have w : T (plus (below c (n+1)) (gate c (n+1)) x) =
        fun i => T (below c (n+1) x) i + T (gate c (n+1) x) i := funext (T.add _ _)
    rw [w,(G.pow (n+1)).add]
    simp only [cost.eq_2,zadd,ZMat.mul,integral,Mat.pow_succ] at r z ⊢
    omega

theorem round_trip (c : Layers P (p+1)) (a : Balanced P G X Y T) :
    zadd (zadd (cost c X G p) (phi P ((integral (gate c 0)).mul T) G (p+1))) (zneg (cost c Y G p)) =
      T.mul (integral (G.pow p)) := by
  apply ZMat.ext; funext x j
  have r := cost_eq c a p (by omega) x j
  rw [below_all,gate_step,gate_period] at r
  simp only [zadd,zneg,phi_head,ZMat.mul,integral,Mat.id,Mat.thenM] at r ⊢
  omega

#print axioms compress
#print axioms round_trip
end SFTDimension.Shear.Recur

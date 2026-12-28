import SFTDimension.WatchFinal

/-! Expand a move for powers into single-step moves, retaining its signed transfer. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed MultiBridgeImage
variable {d e : Nat}

def phi (P : Mat d d) (T : ZMat d e) (G : Mat e e) : Nat → ZMat d e
  | 0 => integral (zero d e)
  | n+1 => zadd ((integral (P.pow n)).mul T) ((phi P T G n).mul (integral G))

private theorem phi_right (P : Mat d d) (G : Mat e e) (W : Mat d e) (n : Nat) :
    phi P (integral (W.thenM G)) G n = (phi P (integral W) G n).mul (integral G) := by
  induction n with
  | zero =>
    apply ZMat.ext; funext x
    exact G.zero.symm
  | succ n ih =>
    rw [phi,phi,ih]
    apply ZMat.ext; funext x j
    exact (G.add _ _ j).symm

theorem slide (P : Mat d d) (G : Mat e e) (W : Mat d e) (n : Nat) :
    Moves P G (W.thenM (G.pow n)) ((P.pow n).thenM W) (phi P (integral W) G n) := by
  induction n generalizing W with
  | zero => exact .refl _
  | succ n ih =>
    have a := ih (W.thenM G)
    have b := Moves.plus (P:=P) (Q:=G) (zero d e) ((P.pow n).thenM W)
    rw [zero_left,zero_left] at b
    have left : (W.thenM G).thenM (G.pow n) = W.thenM (G.pow (n+1)) :=
      Mat.ext (funext fun x => G.pow_turn n (W x))
    have right : P.thenM ((P.pow n).thenM W) = (P.pow (n+1)).thenM W :=
      Mat.ext (funext fun x => congrArg W.act (P.pow_turn n x))
    rw [left,phi_right] at a
    rw [right] at b
    rw [phi,show ∀ R S : ZMat d e, zadd R S = zadd S R from
      fun R S => ZMat.ext (funext fun x => funext fun j => Int.add_comm (R x j) (S x j))]
    exact a.trans b

variable {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e} {n : Nat}

private theorem phi_zero (P : Mat d d) (G : Mat e e) (n : Nat) :
    phi P (integral (zero d e)) G n = integral (zero d e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phi,ih]
    apply ZMat.ext; funext x j
    simp [zadd,ZMat.mul,integral,zero]

private theorem phi_neg (P : Mat d d) (T : ZMat d e) (G : Mat e e) (n : Nat) :
    phi P (zneg T) G n = zneg (phi P T G n) := by
  induction n with
  | zero =>
    apply ZMat.ext; funext x j
    simp [phi,zneg,integral,zero]
  | succ n ih =>
    rw [phi,phi,ih]
    apply ZMat.ext; funext x j
    simp only [zneg,zadd,ZMat.mul,integral,Mat.neg]
    omega

private theorem phi_add (P : Mat d d) (T S : ZMat d e) (G : Mat e e) (n : Nat) :
    phi P (zadd T S) G n = zadd (phi P T G n) (phi P S G n) := by
  induction n with
  | zero =>
    apply ZMat.ext; funext x j
    simp [phi,zadd,integral,zero]
  | succ n ih =>
    rw [phi,phi,phi,ih]
    apply ZMat.ext; funext x j
    simp only [zadd,ZMat.mul,integral,Mat.add]
    omega

theorem expand_moves (h : Moves (P.pow n) (G.pow n) X Y T) :
    Moves P G X Y (phi P T G n) := by
  induction h with
  | refl => rw [phi_zero]; exact .refl _
  | plus C W =>
    rw [commute_plus C,commute_plus C]
    exact (slide P G W n).extra C
  | symm _ ih => rw [phi_neg]; exact ih.symm
  | trans _ _ a b => rw [phi_add]; exact a.trans b

end SFTDimension.Shear.Recur

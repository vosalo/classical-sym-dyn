import SFTDimension.RecurSlide

namespace SFTDimension.Shear.Recur
open Bridge Signed MultiBridgeImage
variable {d e : Nat} {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e}

theorem phi_head (P : Mat d d) (T : ZMat d e) (G : Mat e e) (n : Nat) (x : Vec d) (j : Fin e) :
    phi P T G (n+1) x j = G.pow n (T x) j + phi P ((integral P).mul T) G n x j := by
  induction n generalizing j with
  | zero =>
    simp [phi,zadd,ZMat.mul,integral,zero,Mat.pow,Mat.id]
  | succ n ih =>
    simp only [phi.eq_2]
    change T (P.pow (n+1) x) j + G (phi P T G (n+1) x) j =
      G (G.pow n (T x)) j + (T (P (P.pow n x)) j + G (phi P ((integral P).mul T) G n x) j)
    rw [funext ih,G.add,Mat.pow_succ]
    omega

theorem phi_post (P : Mat d d) (T : ZMat d e) (G : Mat e e) (n : Nat) (x : Vec d) :
    phi P (T.mul (integral G)) G n x = G (phi P T G n x) := by
  induction n with
  | zero => exact G.zero.symm
  | succ n ih =>
    rw [phi,phi]
    funext j
    change G (T (P.pow n x)) j + G (phi P (T.mul (integral G)) G n x) j =
      G (fun i => T (P.pow n x) i + G (phi P T G n x) i) j
    rw [G.add,ih]

theorem phi_sum (P : Mat d d) (G : Mat e e) (D E F H : ZMat d e)
    (h : ∀ x j, D x j + E x j = F x j + H x j) (n : Nat) (x : Vec d) (j : Fin e) :
    phi P D G n x j + phi P E G n x j = phi P F G n x j + phi P H G n x j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have u := congrArg (fun y => G y j) (funext ih)
    dsimp only at u
    rw [G.add,G.add] at u
    simp only [phi.eq_2]
    have w := h (P.pow n x) j
    simp only [zadd,ZMat.mul,integral]
    omega

theorem telescope (a : Balanced P G X Y T) (E : Mat d d) (n : Nat) (x : Vec d) (j : Fin e) :
    phi P (integral (E.thenM Y)) G (n+1) x j + G.pow (n+1) (T (E x)) j +
      G (phi P ((integral (P.thenM E)).mul T) G n x) j =
    phi P (integral (E.thenM X)) G (n+1) x j +
      phi P ((integral (E.thenM P)).mul T) G (n+1) x j := by
  let V := (integral E).mul T
  have b := phi_sum P G (integral (E.thenM Y)) (V.mul (integral G))
    (integral (E.thenM X)) ((integral (E.thenM P)).mul T)
    (by intro y i; change Y (E y) i + G (T (E y)) i = X (E y) i + T (P (E y)) i
        rw [a]; omega) (n+1) x j
  rw [phi_post,show phi P V G (n+1) x = _ from funext (phi_head P V G n x),G.add] at b
  rw [Int.add_assoc]
  exact b

end SFTDimension.Shear.Recur

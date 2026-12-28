import SFTDimension.RecurSlide

/-! The transfer in a balance equation persists when powering the upper
triangular matrices and pulls back along an intertwining matrix. -/
namespace SFTDimension.Shear.Recur
open Bridge Signed MultiBridgeImage
variable {d e : Nat} {P : Mat d d} {G : Mat e e} {X Y : Mat d e} {T : ZMat d e}

theorem bridge_balance (h : Balanced P G X Y T) (n : Nat) :
    Balanced (P.pow n) (G.pow n) (bridgePower P X G n) (bridgePower P Y G n) T := by
  induction n with
  | zero =>
    intro x j
    simp [bridgePower,zero]
  | succ n ih =>
    intro x j
    have eq : bridgePower P Y G n x = fun i =>
        (bridgePower P X G n x i + T (P.pow n x) i) + -G.pow n (T x) i := funext (ih x)
    simp only [bridgePower,plus,Mat.thenM,Mat.pow_succ]
    rw [eq,G.add,G.add,G.neg,h]
    omega

variable {m : Nat} {H : Mat m m} {R : Mat m d}

theorem reduce_balance (a : H.thenM R = R.thenM P) (h : Balanced P G X Y T) :
    Balanced H G (R.thenM X) (R.thenM Y) ((integral R).mul T) := by
  intro x j
  have eq : R (H x) = P (R x) := congrArg (fun M => M.act x) a
  change Y (R x) j = X (R x) j + T (R (H x)) j - G (T (R x)) j
  rw [eq]
  exact h _ _

theorem power_commute (a : H.thenM R = R.thenM P) (n : Nat) :
    (H.pow n).thenM R = R.thenM (P.pow n) := by
  have eq (x) : R (H x) = P (R x) := congrArg (fun M => M.act x) a
  exact Mat.ext (funext (Dim.commute_pow R eq n))

end SFTDimension.Shear.Recur

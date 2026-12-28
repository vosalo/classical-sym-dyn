import SFTDimension.RecurRange

/-! Scale a signed transport to a common power when both delays are
multiples of that power. The new error is an advance of the old one. -/
namespace SFTDimension.Shear.Full
open Signed Signed.Effective ClockTrace.Summand
variable {d e f n p : Nat} {A : Mat d d} {B : Mat e e} {C : Mat f f}

def Aligned (n : Nat) (u : Arrow A B) := n ∣ u.k ∧ n ∣ u.l

theorem Aligned.comp {u : Arrow A B} {v : Arrow B C}
    (h : Aligned p u) (g : Aligned p v) : Aligned p (u.comp v) :=
  ⟨Nat.dvd_add h.1 g.1,Nat.dvd_add g.2 h.2⟩

theorem Aligned.flip {u : Arrow A B} (h : Aligned p u) : Aligned p u.flip :=
  ⟨h.2,h.1⟩

theorem Aligned.of_dvd {u : Arrow A B} (h : Aligned n u) (d : p ∣ n) : Aligned p u :=
  ⟨Nat.dvd_trans d h.1,Nat.dvd_trans d h.2⟩

private theorem div_add (hp : 0 < p) {a b : Nat} (h : p ∣ a) (g : p ∣ b) :
    (a+b)/p = a/p + b/p := by
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [Nat.div_mul_cancel (Nat.dvd_add h g),Nat.add_mul,Nat.div_mul_cancel h,Nat.div_mul_cancel g]

def scale (hp : 0 < p) (u : Arrow A B) (h : Aligned p u) : Arrow (A.pow p) (B.pow p) where
  R := u.R
  S := u.S
  k := u.k / p
  l := u.l / p
  se := by
    constructor
    · simpa only [ZMat.iter_integral] using u.se.power p
    · simpa only [ZMat.iter_integral] using u.se.power_back p
    · intro x
      rw [u.se.rs,← div_add hp h.1 h.2,ZMat.iter_integral,ZMat.iter_integral,
        CycleFire.pow_mul,Nat.div_mul_cancel (Nat.dvd_add h.1 h.2)]
    · intro x
      rw [u.se.sr,← div_add hp h.1 h.2,ZMat.iter_integral,ZMat.iter_integral,
        CycleFire.pow_mul,Nat.div_mul_cancel (Nat.dvd_add h.1 h.2)]

theorem scale_comp (hp : 0 < p) {u : Arrow A B} {v : Arrow B C}
    (h : Aligned p u) (g : Aligned p v) (w : Aligned p (u.comp v)) :
    scale hp (u.comp v) w = (scale hp u h).comp (scale hp v g) := by
  simp only [scale,Transport.comp,div_add hp h.1 g.1,div_add hp g.2 h.2]

theorem scale_flip (hp : 0 < p) {u : Arrow A B}
    (h : Aligned p u) (w : Aligned p u.flip) :
    scale hp u.flip w = (scale hp u h).flip := rfl

theorem scale_nil (hp : 0 < p) {u : Arrow A A} (h : Aligned p u) (a : u.NilError) :
    (scale hp u h).NilError := by
  have eq : errorMap (scale hp u h) = (errorMap u).mul ((integral A).iter (p-1)) := by
    apply ZMat.ext
    funext x i
    change integral (A.pow p) (u.R x) i - (integral (A.pow p)).iter (u.k/p+1) x i =
      (integral A).iter (p-1) (fun j => integral A (u.R x) j + -(integral A).iter (u.k+1) x j) i
    rw [ZMat.add,ZMat.neg,←Transport.iter_add,ZMat.iter_integral,CycleFire.pow_mul,
      Nat.succ_mul,Nat.div_mul_cancel h.1,show u.k+1+(p-1) = u.k+p by omega]
    have eq₁ (y : Vec d) : (integral A).iter (p-1) (integral A y) = integral (A.pow p) y := by
      change (integral A).iter (p-1) ((integral A).iter 1 y) = _
      rw [← Transport.iter_add,show 1+(p-1) = p by omega,ZMat.iter_integral]
    rw [eq₁,ZMat.iter_integral]
    rfl
  unfold Transport.NilError
  rw [eq]
  exact a.advanced _

#print axioms scale_comp
#print axioms scale_flip
#print axioms scale_nil
end SFTDimension.Shear.Full

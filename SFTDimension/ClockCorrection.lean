import SFTDimension.ClockChart

/-! Simultaneous homogeneous correction of both inverse errors. All
operations stay in the original order. In particular we need neither
localization of a ring at a zero divisor nor a nilpotent ideal bound. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring AddCommGroup
open OrderGraph.LocalizedCornerReadout CornerLift

section
variable {R : Type} [Ring R] {c p q x y : R}

def series (c q x y : R) : Nat → R
  | 0 => 0
  | m+1 => c^m*y + series c q x y m*(c*q-x*y)

theorem series_inside (O : ClosedSpec R) (hc : O.mem c) (hq : O.mem q)
    (hx : O.mem x) (hy : O.mem y) (m : Nat) : O.mem (series c q x y m) := by
  have pow (k : Nat) : O.mem (c^k) := by
    induction k with
    | zero => rw [pow_zero]; exact O.one
    | succ k ih => rw [pow_succ]; exact O.mul ih hc
  induction m with
  | zero => exact O.zero
  | succ m ih =>
    rw [series,Ring.sub_eq_add_neg]
    exact O.add (O.mul (pow _) hy) (O.mul ih (O.add (O.mul hc hq) (O.neg (O.mul hx hy))))

private theorem step {v u w : R} (h : p*(c*p-u)=c*p-u) (k : (c*p-u)*p=c*p-u) (m : Nat)
    (ih : c^m*p-v=(c*p-u)^m*p) (e : w=c^m*u+v*(c*p-u)) :
    c^(m+1)*p-w=(c*p-u)^(m+1)*p := by
  have r : (c^m*p-v)*(c*p-u)=(c*p-u)^(m+1) := by
    rw [ih,mul_assoc,h,←pow_succ]
  have eq : c^(m+1)*p-w=(c*p-u)^(m+1) := by
    rw [←r,submul,mul_assoc,h,mulsub,pow_succ,mul_assoc,e]
    grind
  rw [eq,←r,mul_assoc]
  rw [k]

theorem series_errors (cen : ∀ a, c*a=a*c) (hp : p*p=p) (hq : q*q=q)
    (hx : Corner p q x) (hy : Corner q p y) (m : Nat) :
    c^m*p-series c q x y m*x=(c*p-y*x)^m*p ∧
    c^m*q-x*series c q x y m=(c*q-x*y)^m*q := by
  induction m with
  | zero => simp only [series,pow_zero,zero_mul,mul_zero] <;> grind
  | succ m ih =>
    constructor
    · apply step _ _ m ih.1
      · rw [series,right_distrib,mul_assoc,mul_assoc,submul,mul_assoc c q,hx.l,
          mul_assoc (series c q x y m) x,mulsub x,←mul_assoc x c,←cen,mul_assoc c x,hx.r,mul_assoc x y]
      · rw [mulsub,←mul_assoc,←cen,mul_assoc,hp,←mul_assoc,hy.l]
      · rw [submul,mul_assoc,hp,mul_assoc,hx.r]
    · apply step _ _ m ih.2
      · rw [series,left_distrib,←mul_assoc,←move_power c x (cen x),mul_assoc,
          ←mul_assoc x (series c q x y m)]
      · rw [mulsub,←mul_assoc,←cen,mul_assoc,hq,←mul_assoc,hx.l]
      · rw [submul,mul_assoc,hq,mul_assoc,hy.r]

theorem exact_powers (O : ClosedSpec R) (cen : ∀ a, c*a=a*c) (hp : p*p=p) (hq : q*q=q)
    (hx : Corner p q x) (hy : Corner q p y) (hc : O.mem c) (oq : O.mem q)
    (ox : O.mem x) (oy : O.mem y) (nl : Nil (c*p-y*x)) (nr : Nil (c*q-x*y)) :
    ∃ (m : Nat) (z : R), 0<m ∧ O.mem z ∧ z*x=c^m*p ∧ x*z=c^m*q := by
  obtain ⟨i,hi⟩ := nl
  obtain ⟨j,hj⟩ := nr
  let m := i+j+1
  obtain ⟨l,r⟩ := series_errors cen hp hq hx hy m
  have a : (c*p-y*x)^m=0 := by rw [show m=i+(j+1) by omega,pow_add,hi,zero_mul]
  have b : (c*q-x*y)^m=0 := by rw [show m=j+(i+1) by omega,pow_add,hj,zero_mul]
  rw [a,zero_mul,sub_eq_zero_iff] at l
  rw [b,zero_mul,sub_eq_zero_iff] at r
  exact ⟨m,_,by omega,series_inside O hc oq ox oy m,l.symm,r.symm⟩

end
end SFTDimension.ClockTrace

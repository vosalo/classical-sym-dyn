import SFTDimension.ClockPositive
import SFTDimension.UnipotentCharacter

namespace SFTDimension.ClockTrace.Summand
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
variable {n d : Nat} {C : ZMat n n} {A : ZMat d d}
variable (D : Summand C A)
local notation "M" => End.integralMap C

theorem nil_on_summand (a : Algebra M) (h : proj M a=0) (N : ZMat d d)
    (action : ∀ x, (M*a.val) (End.castVec (D.inc x))=End.castVec (D.inc (N x))) :
    ∃ m, ∀ x, N.iter m x=fun _=>0 := by
  obtain ⟨m,hm⟩ := raw_nil M a ((quotient_image M).ker _ |>.mp h)
  have it (k : Nat) (x : Vec d) :
      ((M*a.val)^k) (End.castVec (D.inc x))=End.castVec (D.inc (N.iter k x)) := by
    induction k with
    | zero => rw [pow_zero]; exact End.scalar_one _
    | succ k ih =>
      rw [pow_succ,←End.pow_comm_self]
      change (M*a.val) (((M*a.val)^k) (End.castVec (D.inc x)))=_
      rw [ih,action]; rfl
  refine ⟨m,fun x=>?_⟩
  have t := it m x
  rw [hm] at t
  change End.scalar 0 _=_ at t
  rw [End.scalar_zero] at t
  have z : D.inc (N.iter m x)=fun _=>0 := by
    funext i
    have e : (D.inc (N.iter m x) i:Rat)=0 := congrFun t.symm i
    simpa using e
  rw [←D.retract (N.iter m x),z,D.get.zero]

theorem proj_power (k : Nat) : proj M (clock M^k*D.obj)=time M^k*D.ideal.e := by
  rw [(quotient_image M).mul,(quotient_image M).power]; rfl

theorem loop_eval (u : Transport A A) (x : Vec d) :
    (M*(D.incl D u.R u.se.forward).val) (End.castVec (D.inc x))=
    End.castVec (D.inc (A (u.R x))) := by
  change M (End.integralMap (D.block D u.R) (End.castVec (D.inc x)))=_
  rw [End.integral_eval,End.integral_eval,block_act,D.retract,D.into]

theorem pow_eval (k : Nat) (x : Vec d) :
    (M*(clock M^k*D.obj).val) (End.castVec (D.inc x))=
    End.castVec (D.inc (A.iter (k+1) x)) := by
  change M ((clock M^k).val (End.integralMap (D.block D _) (End.castVec (D.inc x))))=_
  rw [pow_val,←End.integral_power,End.integral_eval,End.integral_eval,End.integral_eval,
    obj_act,D.retract,D.output,D.into]
  rfl

def errorMap (u : Transport A A) : ZMat d d where
  act x i := A (u.R x) i-A.iter (u.k+1) x i
  add x y i := by
    rw [funext (u.R.add _ _),A.add,ZMat.add]; omega

theorem loop_nil (u : Transport A A) (h : D.observe D u=D.ideal.e) :
    ∃ m, ∀ x, (errorMap u).iter m x=fun _=>0 := by
  have eq : proj M (D.incl D u.R u.se.forward)=proj M (clock M^u.k*D.obj) := by
    rw [D.proj_power,←h]
    exact (undo M _ _).symm
  apply D.nil_on_summand (D.incl D u.R u.se.forward-clock M^u.k*D.obj)
  · exact ((quotient_image M).ker _).mpr ((project_eq M _ _).mp eq)
  · intro x
    change (M*((D.incl D u.R u.se.forward).val-(clock M^u.k*D.obj).val)) _=_
    rw [mulsub]
    funext i
    change (M*(D.incl D u.R u.se.forward).val) (End.castVec (D.inc x)) i +
      (-1:Rat)*(M*(clock M^u.k*D.obj).val) (End.castVec (D.inc x)) i=_
    rw [D.loop_eval,D.pow_eval]
    have w : D.inc (errorMap u x) i=D.inc (A (u.R x)) i + -D.inc (A.iter (u.k+1) x) i := by
      change D.inc (fun j=>A (u.R x) j + -A.iter (u.k+1) x j) i=_
      rw [D.inc.add,D.inc.neg]
    simp only [End.castVec,w,Rat.intCast_add,Rat.intCast_neg,Ring.neg_mul,one_mul]

end SFTDimension.ClockTrace.Summand

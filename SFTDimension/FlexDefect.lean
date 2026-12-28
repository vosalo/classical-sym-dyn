import SFTDimension.FlexRealize
import SFTDimension.UnipotentCharacter

namespace SFTDimension.ClockTrace.Flex.Part
open SFTDimension.ClockTrace.Summand (errorMap)
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed Signed.Effective
variable {n d : Nat} {C : ZMat n n} {A : ZMat d d}
variable {F : Cut C} (D : Part F A)
local notation "M" => End.integralMap C

theorem nil_on_summand (a : Algebra F.setup) (h : proj F.setup a=0) (N : ZMat d d)
    (action : ∀ x, (M*a.val) (End.castVec (D.inc x))=End.castVec (D.inc (N x))) :
    ∃ m, ∀ x, N.iter m x=fun _=>0 := by
  obtain ⟨m,hm⟩ := raw_nil F.setup a ((quotient_image F.setup).ker _ |>.mp h)
  change (M*a.val)^m = 0 at hm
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

theorem proj_power (k : Nat) : proj F.setup (clock F.setup^k*D.obj)=time F.setup^k*D.ideal.e := by
  rw [(quotient_image F.setup).mul,(quotient_image F.setup).power]; rfl

theorem loop_eval (u : Transport A A) (f : D.Allows D u.R) (x : Vec d) :
    (M*(D.incl D u.R f).val) (End.castVec (D.inc x))=
    End.castVec (D.inc (A (u.R x))) := by
  change M (End.integralMap (D.block D.toSummand u.R) (End.castVec (D.inc x)))=_
  rw [End.integral_eval,End.integral_eval,Summand.block_act,D.retract,D.into]

theorem pow_eval (k : Nat) (x : Vec d) :
    (M*(clock F.setup^k*D.obj).val) (End.castVec (D.inc x))=
    End.castVec (D.inc (A.iter (k+1) x)) := by
  change M ((clock F.setup^k).val (End.integralMap (D.block D.toSummand _) (End.castVec (D.inc x))))=_
  rw [pow_val F,←End.integral_power,End.integral_eval,End.integral_eval,End.integral_eval,
    Summand.obj_act,D.retract,D.toSummand.output,D.into]
  rfl

theorem loop_nil (u : Transport A A) (f : D.Allows D u.R) (g : D.Allows D u.S)
    (h : (D.read D u f g).pair.x=D.ideal.e) :
    ∃ m, ∀ x, (errorMap u).iter m x=fun _=>0 := by
  have eq : proj F.setup (D.incl D u.R f)=proj F.setup (clock F.setup^u.k*D.obj) := by
    rw [D.proj_power,←h]
    exact (undo F.setup u.k _).symm
  apply D.nil_on_summand (D.incl D u.R f-clock F.setup^u.k*D.obj)
  · exact ((quotient_image F.setup).ker _).mpr ((project_eq F.setup _ _).mp eq)
  · intro x
    change (M*((D.incl D u.R f).val-(clock F.setup^u.k*D.obj).val)) _=_
    rw [mulsub]
    funext i
    change (M*(D.incl D u.R f).val) (End.castVec (D.inc x)) i +
      (-1:Rat)*(M*(clock F.setup^u.k*D.obj).val) (End.castVec (D.inc x)) i=_
    rw [D.loop_eval u f,D.pow_eval]
    have w : D.inc (errorMap u x) i=D.inc (A (u.R x)) i + -D.inc (A.iter (u.k+1) x) i := by
      change D.inc (fun j=>A (u.R x) j + -A.iter (u.k+1) x j) i=_
      rw [D.inc.add,D.inc.neg]
    simp only [End.castVec,w,Rat.intCast_add,Rat.intCast_neg,Ring.neg_mul,one_mul]


variable {e : Nat} {B : ZMat e e} (E : Part F B)

theorem ratio_nil (u v : Transport A B)
    (a : D.Allows E u.R) (b : E.Allows D u.S) (c : D.Allows E v.R) (d : E.Allows D v.S)
    (eq : (D.read E u a b).pair.x=(D.read E v c d).pair.x) :
    ∃ m, ∀ x, (errorMap (u.comp v.flip)).iter m x=fun _=>0 := by
  refine D.loop_nil (u.comp v.flip) (D.allows_mul E D a d) (D.allows_mul E D c b) ?_
  rw [D.read_comp E D u v.flip a b d c,eq]
  exact (D.read E v c d).pair.yx

#print axioms ratio_nil
end SFTDimension.ClockTrace.Flex.Part

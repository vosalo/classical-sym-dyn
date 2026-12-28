import SFTDimension.ClockPrescribed

/-! Equivalence with integral SE, with two independently specified delays
on the descent from an SE. No positivity or SG assumptions in this file. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed
open OrderGraph.CornerCoordinateEvaluation CornerLift
variable {n : Nat} (T : End n)

def delay (k : Nat) (x : RingQ T) := (timeUnit T).back^k*x

theorem undo (k : Nat) (x : RingQ T) : time T^k*delay T k x=x := by
  rw [delay,←mul_assoc,←prod_power _ _ (time_central T _) k,
    show time T*(timeUnit T).back=1 from (timeUnit T).r]
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih => rw [pow_succ,mul_one,ih]

theorem cancel_time (k : Nat) : Function.Injective (fun a=>time T^k*a) := by
  induction k with
  | zero => simp only [pow_zero,one_mul]; exact fun _ _ h=>h
  | succ k ih =>
    intro x y h
    change time T^(k+1)*x=time T^(k+1)*y at h
    rw [pow_succ,mul_assoc,mul_assoc] at h
    exact time_inj T (ih h)

theorem delay_corner {p q x : RingQ T} (h : Corner p q x) (k : Nat) :
    Corner p q (delay T k x) := by
  constructor
  · apply cancel_time T k
    dsimp only
    rw [←mul_assoc,move_power _ _ (time_central T q),mul_assoc,undo,h.l]
  · apply cancel_time T k
    dsimp only
    rw [←mul_assoc,undo,h.r]

theorem delay_product {x y p : RingQ T} {k l : Nat} (h : y*x=time T^(k+l)*p) :
    delay T l y*delay T k x=p := by
  apply cancel_time T (k+l)
  dsimp only
  rw [←h,Nat.add_comm k l,pow_add,mul_assoc,←mul_assoc (time T^k),
    move_power _ _ (time_central T (delay T l y)),mul_assoc,undo,←mul_assoc,undo]

namespace Summand
variable {d e : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e}
variable (D : Summand C A) (E : Summand C B)
local notation "M" => End.integralMap C
variable {R : ZMat d e} {S : ZMat e d} {k l : Nat}

theorem incl_support (f : ∀ x,R (A x)=B (R x)) :
    Corner D.ideal.e E.ideal.e (proj M (D.incl E R f)) := by
  change Corner (proj M D.obj) (proj M E.obj) _
  constructor
  · rw [←(quotient_image M).mul]
    apply congrArg (proj M); apply Subtype.ext
    change End.integralMap _*End.integralMap _=End.integralMap _
    rw [←End.integral_comp]; apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change E.inc (E.get (E.inc (R (D.get x))))=_
    rw [E.retract]; rfl
  · rw [←(quotient_image M).mul]
    apply congrArg (proj M); apply Subtype.ext
    change End.integralMap _*End.integralMap _=End.integralMap _
    rw [←End.integral_comp]; apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change E.inc (R (D.get (D.inc (D.get x))))=_
    rw [D.retract]; rfl

theorem incl_prod (f : ∀ x,R (A x)=B (R x)) (g : ∀ x,S (B x)=A (S x))
    (h : ∀ x,S (R x)=A.iter k x) :
    proj M (E.incl D S g)*proj M (D.incl E R f)=time M^k*D.ideal.e := by
  change _=proj M (clock M)^k*proj M D.obj
  rw [←(quotient_image M).mul,←(quotient_image M).power,←(quotient_image M).mul]
  apply congrArg (proj M); apply Subtype.ext
  change End.integralMap _*End.integralMap _=(clock M^k).val*End.integralMap _
  rw [pow_val,←End.integral_power,←End.integral_comp,←End.integral_comp]
  apply congrArg End.integralMap
  apply ZMat.ext; funext x
  change D.inc (S (E.get (E.inc (R (D.get x)))))=C.iter k (D.inc (D.get x))
  rw [E.retract,h,D.output]

def descend (h : IntegralSE A B R S (k+l)) : D.Target E where
  pair := {
    x := delay M k (proj M (D.incl E R h.forward))
    y := delay M l (proj M (E.incl D S h.backward))
    sx := delay_corner M (D.incl_support E h.forward) k
    sy := delay_corner M (E.incl_support D h.backward) l
    yx := delay_product M (D.incl_prod E h.forward h.backward h.rs)
    xy := delay_product M (by rw [Nat.add_comm l k]; exact E.incl_prod D h.backward h.forward h.sr) }
  xloc := ⟨k,by rw [show (timeUnit M).val=time M from rfl,undo]; exact ⟨_,⟨_,rfl⟩,rfl⟩⟩
  yloc := ⟨l,by rw [show (timeUnit M).val=time M from rfl,undo]; exact ⟨_,⟨_,rfl⟩,rfl⟩⟩

theorem onto (u : D.Target E) :
    ∃ (k j : Nat) (P : ZMat d e) (Q : ZMat e d) (h : IntegralSE A B P Q (k+j)),
      D.descend E h=u := by
  obtain ⟨i,j,P,Q,h,t⟩ := D.realize E u
  refine ⟨i,j,P,Q,h,LocalPair.ext ?_⟩
  apply cancel_time M i
  exact (undo M _ _).trans t

theorem rank_eq (h : IntegralSE A B R S k) : D.ideal.rank=E.ideal.rank :=
  D.ideal.same_rank E.ideal (D.descend E (k:=k) (l:=0) h).pair

end Summand
end SFTDimension.ClockTrace

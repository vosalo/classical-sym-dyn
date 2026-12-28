import SFTDimension.FlexSample
import SFTDimension.ClockDefect

/-! Literal integral comparison respecting a rational subalgebra. In this
specialization the central time is the original integral endomorphism. -/
namespace SFTDimension.ClockTrace.Flex
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed
open OrderGraph.CornerCoordinateEvaluation CornerLift OrderGraph.LocalizedCornerReadout
open FreeCoordinateElimination (Row Chart)
variable {n d e f : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e} {G : ZMat f f}

structure Cut (C : ZMat n n) where
  ring : ClosedSpec (End n)
  scalar : ∀ a, ring.mem (End.scalar a)
  rows : List (Row (n*n))
  spec : ∀ x, FreeCoordinateElimination.Chart.Solves rows (pack x) ↔ ring.mem x
  inside : ring.mem (End.integralMap C)
  comm : ∀ x, ring.mem x → End.integralMap C*x=x*End.integralMap C

def Cut.setup (F : Cut C) : Setup n :=
  ⟨F.ring,F.scalar,F.rows,F.spec,End.integralMap C,F.inside,F.comm⟩

structure Part (F : Cut C) (A : ZMat d d) extends Summand C A where
  valid : F.ring.mem (End.integralMap (toSummand.block toSummand (integral (Mat.id _))))

variable (T : Setup n)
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

namespace Part
variable {F : Cut C} (D : Part F A) (E : Part F B) (H : Part F G)
local notation "M" => F.setup

def Allows (R : ZMat d e) := F.ring.mem (End.integralMap (D.block E.toSummand R))

def incl (R : ZMat d e) (h : D.Allows E R) : Algebra M :=
  ⟨End.integralMap (D.block E.toSummand R),h⟩

def obj := D.incl D (integral (Mat.id _)) D.valid
theorem idem : D.obj*D.obj=D.obj :=
  by have h := congrArg Subtype.val D.toSummand.idem; exact Subtype.ext h
theorem ord : (rawOrder M).mem D.obj := ⟨_,rfl⟩
def ideal : Ideal M where
  e := proj M D.obj
  idem := by rw [←(quotient_image M).mul,D.idem]
  ord := ⟨_,D.ord,rfl⟩
abbrev Target := Map M D.ideal.e E.ideal.e
theorem ordinary_time (F : Cut C) : (ordinary F.setup).mem (time F.setup) :=
  ⟨clock F.setup,⟨C,rfl⟩,rfl⟩

theorem pow_val (F : Cut C) (k : Nat) : (clock F.setup^k).val=(End.integralMap C)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,pow_succ,←ih]; rfl

variable {R : ZMat d e} {S : ZMat e d} {k l : Nat}
theorem incl_support (f : D.Allows E R) :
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

theorem incl_prod (f : D.Allows E R) (g : E.Allows D S)
    (h : ∀ x,S (R x)=A.iter k x) :
    proj M (E.incl D S g)*proj M (D.incl E R f)=time M^k*D.ideal.e := by
  change _=proj M (clock M)^k*proj M D.obj
  rw [←(quotient_image M).mul,←(quotient_image M).power,←(quotient_image M).mul]
  apply congrArg (proj M); apply Subtype.ext
  change End.integralMap _*End.integralMap _=(clock M^k).val*End.integralMap _
  rw [pow_val F,←End.integral_power,←End.integral_comp,←End.integral_comp]
  apply congrArg End.integralMap
  apply ZMat.ext; funext x
  change D.inc (S (E.get (E.inc (R (D.get x)))))=C.iter k (D.inc (D.get x))
  rw [E.retract,h,D.toSummand.output]

def descend (h : IntegralSE A B R S (k+l)) (f : D.Allows E R) (g : E.Allows D S) : D.Target E where
  pair := {
    x := delay M k (proj M (D.incl E R f))
    y := delay M l (proj M (E.incl D S g))
    sx := delay_corner M (D.incl_support E f) k
    sy := delay_corner M (E.incl_support D g) l
    yx := delay_product M (D.incl_prod E f g h.rs)
    xy := delay_product M (by rw [Nat.add_comm l k]; exact E.incl_prod D g f h.sr) }
  xloc := ⟨k,by rw [show (timeUnit M).val=time M from rfl,undo]; exact ⟨_,⟨_,rfl⟩,rfl⟩⟩
  yloc := ⟨l,by rw [show (timeUnit M).val=time M from rfl,undo]; exact ⟨_,⟨_,rfl⟩,rfl⟩⟩


def read (u : Transport A B) (f : D.Allows E u.R) (g : E.Allows D u.S) : D.Target E :=
  D.descend E u.se f g

theorem allows_mul {U : ZMat e f} (a : D.Allows E R) (b : E.Allows H U) :
    D.Allows H (R.mul U) := by
  have eq : End.integralMap (D.block H.toSummand (R.mul U)) =
      End.integralMap (E.block H.toSummand U) * End.integralMap (D.block E.toSummand R) := by
    rw [←End.integral_comp]; apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change H.inc (U (R (D.get x)))=H.inc (U (E.get (E.inc (R (D.get x)))))
    rw [E.retract]
  unfold Allows; rw [eq]; exact F.ring.mul b a

theorem read_comp (u : Transport A B) (v : Transport B G)
    (a : D.Allows E u.R) (b : E.Allows D u.S) (c : E.Allows H v.R) (d : H.Allows E v.S) :
    (D.read H (u.comp v) (D.allows_mul E H a c) (H.allows_mul E D d b)).pair.x =
      (E.read H v c d).pair.x * (D.read E u a b).pair.x := by
  apply cancel_time M (u.k+v.k)
  dsimp only
  rw [Nat.add_comm u.k v.k,pow_add,mul_assoc (time M^v.k) _ ((E.read H v c d).pair.x * _),
    ←mul_assoc (time M^u.k) ((E.read H v c d).pair.x),move_power _ _ (time_central M ((E.read H v c d).pair.x)),
    mul_assoc ((E.read H v c d).pair.x),←mul_assoc (time M^v.k) ((E.read H v c d).pair.x)]
  rw [←pow_add,Nat.add_comm v.k u.k]
  change time M^(u.comp v).k * delay M _ _ =
    time M^v.k * delay M _ _ * (time M^u.k * delay M _ _)
  rw [undo,undo,undo,←(quotient_image M).mul]
  apply congrArg (proj M); apply Subtype.ext
  change End.integralMap _=End.integralMap _*End.integralMap _
  rw [←End.integral_comp]
  apply congrArg End.integralMap; apply ZMat.ext; funext x
  change H.inc (v.R (u.R (D.get x)))=H.inc (v.R (E.get (E.inc (u.R (D.get x)))))
  rw [E.retract]

end Part
end SFTDimension.ClockTrace.Flex

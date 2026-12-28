import SFTDimension.ClockLift
import SFTDimension.ClockRank
import SFTDimension.SignedRelationTail

/-! Block inclusion and compression for the two original clocks. -/
namespace SFTDimension.ClockTrace
open Lean.Grind Semiring OrderGraph.RationalCoordinate Signed
open Signed.RelationTail (join first last first_join last_join join_left join_right)
variable {n d e : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e}

structure Summand (C : ZMat n n) (A : ZMat d d) where
  inc : ZMat d n
  get : ZMat n d
  retract : ∀ x, get (inc x)=x
  into : ∀ x, C (inc x)=inc (A x)
  out : ∀ x, get (C x)=A (get x)

def diag (A : ZMat d d) (B : ZMat e e) : ZMat (d+e) (d+e) where
  act x := join (A (first x)) (B (last x))
  add x y i := by
    cases i using Fin.addCases <;> simp only [join_left,join_right] 
    · exact A.add _ _ _
    · exact B.add _ _ _

def fst (A : ZMat d d) (B : ZMat e e) : Summand (diag A B) A where
  inc := ⟨fun x=>join x (fun _=>0),by
    intro x y i; cases i using Fin.addCases <;> simp only [join_left,join_right] <;> rfl⟩
  get := ⟨first,fun _ _ _=>rfl⟩
  retract x := first_join x (fun _ : Fin e=>0)
  into x := by simp [diag, first_join,last_join,B.zero]
  out x := first_join _ _

def snd (A : ZMat d d) (B : ZMat e e) : Summand (diag A B) B where
  inc := ⟨fun x=>join (fun _=>0) x,by
    intro x y i; cases i using Fin.addCases <;> simp only [join_left,join_right] <;> rfl⟩
  get := ⟨last,fun _ _ _=>rfl⟩
  retract x := last_join (fun _ : Fin d=>0) x
  into x := by simp [diag, first_join,last_join,A.zero]
  out x := last_join _ _

namespace Summand
variable (D : Summand C A) (E : Summand C B)
local notation "T" => End.integralMap C

def block (R : ZMat d e) := (D.get.mul R).mul E.inc

def takeBlock (X : ZMat n n) := (D.inc.mul X).mul E.get

theorem block_act (R : ZMat d e) (x) : D.block E R x=E.inc (R (D.get x)) := rfl

theorem take_act (X : ZMat n n) (x) : D.takeBlock E X x=E.get (X (D.inc x)) := rfl

def incl (R : ZMat d e) (h : ∀ x,R (A x)=B (R x)) : Algebra T :=
  ⟨End.integralMap (D.block E R),by
    change T*End.integralMap _=End.integralMap _*T
    rw [←End.integral_comp,←End.integral_comp]
    apply congrArg End.integralMap
    apply ZMat.ext; funext x
    change C (D.block E R x)=D.block E R (C x)
    rw [block_act,block_act,E.into,D.out,h]⟩

def obj := D.incl D (integral (Mat.id _)) (fun _=>rfl)

theorem obj_act (x) : D.block D (integral (Mat.id _)) x=D.inc (D.get x) := rfl

theorem idem : D.obj*D.obj=D.obj := by
  apply Subtype.ext
  change End.integralMap _*End.integralMap _=End.integralMap _
  rw [←End.integral_comp]; apply congrArg End.integralMap
  apply ZMat.ext; funext x
  change D.inc (D.get (D.inc (D.get x)))=D.inc (D.get x)
  rw [D.retract]

theorem ord : (rawOrder T).mem D.obj := ⟨_,rfl⟩

def ideal : Ideal T where
  e := proj T D.obj
  idem := by rw [←(quotient_image T).mul,D.idem]
  ord := ⟨_,D.ord,rfl⟩

def chart := D.ideal.chart (show (ordinary T).mem (time T) from ⟨clock T,⟨C,rfl⟩,rfl⟩)

theorem output (k : Nat) (x) : C.iter k (D.inc x)=D.inc (A.iter k x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg C.act ih).trans (D.into _)

theorem extract {X : ZMat n n} (h : T*End.integralMap X=End.integralMap X*T)
    (x) : D.takeBlock E X (A x)=B (D.takeBlock E X x) := by
  rw [←End.integral_comp,←End.integral_comp] at h
  have g : C (X (D.inc x))=X (C (D.inc x)) :=
    congrFun (congrArg ZMat.act (End.integralMap_inj h)) _
  rw [take_act,take_act,←D.into,←g,E.out]

end Summand
end SFTDimension.ClockTrace

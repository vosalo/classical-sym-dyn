import SFTDimension.FlexFlagRing
import SFTDimension.FlagTriangleBlocks

namespace SFTDimension.FlagTriangle
open Bridge Signed ClockTrace ClockTrace.Flex OrderGraph.RationalCoordinate
open Signed.RelationTail (join first last first_join last_join)
variable {n d e r f : Nat} {C J : ZMat n n} {A : ZMat (d+e) (d+e)} {B : ZMat (r+f) (r+f)}

def projDn (d e : Nat) := (snd d e).mul (dn d e)

theorem proj_id (x : Vec (d+e)) : projDn d e (projDn d e x) = projDn d e x := by
  change dn d e (bot (dn d e (bot x)))=_
  rw [bot_dn]; rfl

theorem tri_proj (R : ZMat (d+e) (r+f)) :
    Tri R ↔ ∀ x, projDn r f (R (projDn d e x)) = R (projDn d e x) := by
  constructor
  · intro h x
    change dn r f (bot (R (dn d e (bot x)))) = R (dn d e (bot x))
    rw [h.downstream,bot_dn]
  · intro h
    apply ZMat.ext; funext x
    change top (R (dn d e x)) = fun _=>0
    have v := h (dn d e x)
    change dn r f (bot (R (dn d e (bot (dn d e x))))) = R (dn d e (bot (dn d e x))) at v
    rw [bot_dn] at v
    exact (congrArg top v.symm).trans (top_dn _)

def projectors (d e r f : Nat) := diag (projDn d e) (projDn r f)

theorem projectors_id (d e r f : Nat) :
    (projectors d e r f).mul (projectors d e r f)=projectors d e r f := by
  apply ZMat.ext; funext x
  change projectors d e r f (projectors d e r f x)=_
  simp only [projectors,diag,first_join,last_join,proj_id]

theorem projectors_good (a : Tri A) (b : Tri B) :
    ((projectors d e r f).mul (diag A B)).mul (projectors d e r f) =
      (projectors d e r f).mul (diag A B) := by
  apply ZMat.ext; funext x
  change projectors d e r f (diag A B (projectors d e r f x))=diag A B (projectors d e r f x)
  simp only [projectors,diag,first_join,last_join,(tri_proj A).mp a,(tri_proj B).mp b]

structure Placed (J : ZMat n n) (D : Summand C A) : Prop where
  inc : ∀ x, J (D.inc x)=D.inc (projDn d e x)
  get : ∀ x, D.get (J x)=projDn d e (D.get x)

theorem place_one (A : ZMat (d+e) (d+e)) (B : ZMat (r+f) (r+f)) :
    Placed (projectors d e r f) (ClockTrace.fst A B) := by
  constructor <;> intro x <;> simp [ClockTrace.fst,projectors,diag,first_join,last_join,ZMat.zero]

theorem place_two (A : ZMat (d+e) (d+e)) (B : ZMat (r+f) (r+f)) :
    Placed (projectors d e r f) (ClockTrace.snd A B) := by
  constructor <;> intro x <;> simp [ClockTrace.snd,projectors,diag,first_join,last_join,ZMat.zero]

variable {D : Summand C A} {E : Summand C B}

theorem Placed.test (s : Placed J D) (t : Placed J E) (R : ZMat (d+e) (r+f)) :
    (J.mul (D.block E R)).mul J=J.mul (D.block E R) ↔ Tri R := by
  rw [tri_proj]
  constructor
  · intro h x
    have w := congrArg (fun U : ZMat n n => U (D.inc x)) h
    change J (E.inc (R (D.get (J (D.inc x)))))=E.inc (R (D.get (J (D.inc x)))) at w
    rw [s.get,D.retract,t.inc] at w
    simpa only [E.retract] using congrArg E.get.act w
  · intro h
    apply ZMat.ext; funext x
    change J (E.inc (R (D.get (J x))))=E.inc (R (D.get (J x)))
    rw [s.get,t.inc,h]

variable {id : J.mul J=J} {good : (J.mul C).mul J=J.mul C}

def Placed.part (s : Placed J D) (i : J.mul J=J) (w : (J.mul C).mul J=J.mul C) :
    Part (flagCut C J i w) A where
  toSummand := D
  valid := (flag_mem i w _ D.obj.property).mpr ((s.test s _).mpr
    ((tri_proj _).mpr proj_id))

theorem Placed.allows (s : Placed J D) (t : Placed J E) (R : ZMat (d+e) (r+f))
    (h : ∀ x,R (A x)=B (R x)) :
    (s.part id good).Allows (t.part id good) R ↔ Tri R :=
  (flag_mem id good _ (D.incl E R h).property).trans (s.test t _)

#print axioms Placed.allows
end SFTDimension.FlagTriangle

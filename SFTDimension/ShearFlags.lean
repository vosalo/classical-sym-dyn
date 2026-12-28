import SFTDimension.ShearAcross
import SFTDimension.FlexFlagRing

/-! A rational comparison algebra on two clocks with an arbitrary finite
family of matched invariant projectors. All conditions use the same maps. -/
namespace SFTDimension.Shear
open Signed ClockTrace ClockTrace.Flex OrderGraph.RationalCoordinate
open Signed.RelationTail (join first last first_join last_join)
variable {n d e : Nat} {C : ZMat n n} {A : ZMat d d} {B : ZMat e e}
    {L : List (ZMat d d × ZMat e e)}

def meet (D E : Cut C) : Cut C where
  ring := {
    mem := fun x => D.ring.mem x ∧ E.ring.mem x
    zero := ⟨D.ring.zero,E.ring.zero⟩
    one := ⟨D.ring.one,E.ring.one⟩
    add := fun a b => ⟨D.ring.add a.1 b.1,E.ring.add a.2 b.2⟩
    mul := fun a b => ⟨D.ring.mul a.1 b.1,E.ring.mul a.2 b.2⟩
    neg := fun a => ⟨D.ring.neg a.1,E.ring.neg a.2⟩ }
  scalar := fun a => ⟨D.scalar a,E.scalar a⟩
  rows := D.rows ++ E.rows
  spec := by
    intro x
    change _ ↔ D.ring.mem x ∧ E.ring.mem x
    rw [←D.spec,←E.spec]
    constructor
    · intro h
      exact ⟨fun r u => h r (List.mem_append_left _ u),fun r u => h r (List.mem_append_right _ u)⟩
    · rintro ⟨a,b⟩ r h
      exact (List.mem_append.mp h).elim (a r) (b r)
  inside := ⟨D.inside,E.inside⟩
  comm := fun x h => D.comm x h.1

theorem Good.diagonal {J : ZMat d d} {K : ZMat e e}
    (a : Good A J) (b : Good B K) : Good (diag A B) (diag J K) := by
  have a1 (x) : J (J x) = J x := congrFun (congrArg ZMat.act a.1) x
  have b1 (x) : K (K x) = K x := congrFun (congrArg ZMat.act b.1) x
  have a2 (x) : J (A (J x)) = A (J x) := congrFun (congrArg ZMat.act a.2) x
  have b2 (x) : K (B (K x)) = B (K x) := congrFun (congrArg ZMat.act b.2) x
  constructor
  · apply ZMat.ext; funext x
    change diag J K (diag J K x)=_
    simp only [diag,first_join,last_join,a1,b1]
  · apply ZMat.ext; funext x
    change diag J K (diag A B (diag J K x))=diag A B (diag J K x)
    simp only [diag,first_join,last_join,a2,b2]

def pairCut {L : List (ZMat d d × ZMat e e)} (h : GoodList A B L) : Cut (diag A B) :=
  match L with
  | [] => flagCut (diag A B) (integral (Mat.id _)) rfl rfl
  | j :: l =>
    let k := h j List.mem_cons_self
    let a := Good.diagonal k.1 k.2
    meet (flagCut _ _ a.1 a.2) (pairCut (L:=l)
      (fun u m => h u (List.mem_cons_of_mem _ m)))

theorem pair_mem (h : GoodList A B L) (X : ZMat (d+e) (d+e))
    (c : End.integralMap (diag A B)*End.integralMap X=End.integralMap X*End.integralMap (diag A B)) :
    (pairCut h).ring.mem (End.integralMap X) ↔
      ∀ j ∈ L, ((diag j.1 j.2).mul X).mul (diag j.1 j.2) = (diag j.1 j.2).mul X := by
  induction L with
  | nil =>
    rw [pairCut,flag_mem _ _ _ c]
    exact ⟨fun _ _ m=>by contradiction,fun _=>rfl⟩
  | cons j l ih =>
    let k := h j List.mem_cons_self
    let a := Good.diagonal k.1 k.2
    let b : GoodList A B l := fun u m => h u (List.mem_cons_of_mem _ m)
    rw [pairCut]
    change (flagCut _ _ a.1 a.2).ring.mem (End.integralMap X) ∧
      (pairCut b).ring.mem (End.integralMap X) ↔ _
    rw [flag_mem _ _ _ c,ih b,List.forall_mem_cons]

structure Respects (D : Summand C A) (U : ZMat n n) (J : ZMat d d) : Prop where
  inc : ∀ x, U (D.inc x)=D.inc (J x)
  get : ∀ x, D.get (U x)=J (D.get x)

theorem respects1 (A : ZMat d d) (B : ZMat e e) (J : ZMat d d) (K : ZMat e e) :
    Respects (ClockTrace.fst A B) (diag J K) J := by
  constructor <;> intro x <;> simp [ClockTrace.fst,diag,first_join,last_join,ZMat.zero]

theorem respects2 (A : ZMat d d) (B : ZMat e e) (J : ZMat d d) (K : ZMat e e) :
    Respects (ClockTrace.snd A B) (diag J K) K := by
  constructor <;> intro x <;> simp [ClockTrace.snd,diag,first_join,last_join,ZMat.zero]

theorem Respects.test {D : Summand C A} {E : Summand C B}
    {U : ZMat n n} {J : ZMat d d} {K : ZMat e e}
    (s : Respects D U J) (t : Respects E U K) (R : ZMat d e) :
    (U.mul (D.block E R)).mul U=U.mul (D.block E R) ↔ (J.mul R).mul K=J.mul R := by
  constructor
  · intro h
    apply ZMat.ext; funext x
    have w := congrArg (fun V : ZMat n n => V (D.inc x)) h
    change U (E.inc (R (D.get (U (D.inc x)))))=E.inc (R (D.get (U (D.inc x)))) at w
    rw [s.get,D.retract,t.inc] at w
    change K (R (J x))=R (J x)
    simpa only [E.retract] using congrArg E.get.act w
  · intro h
    apply ZMat.ext; funext x
    change U (E.inc (R (D.get (U x))))=E.inc (R (D.get (U x)))
    rw [s.get,t.inc]
    exact congrArg E.inc.act (congrFun (congrArg ZMat.act h) (D.get x))

def part1 (h : GoodList A B L) : Part (pairCut h) A where
  toSummand := ClockTrace.fst A B
  valid := by
    apply (pair_mem h _ (ClockTrace.fst A B).obj.property).mpr
    intro j m
    have a := respects1 A B j.1 j.2
    exact (a.test a _).mpr (h j m).1.1

def part2 (h : GoodList A B L) : Part (pairCut h) B where
  toSummand := ClockTrace.snd A B
  valid := by
    apply (pair_mem h _ (ClockTrace.snd A B).obj.property).mpr
    intro j m
    have a := respects2 A B j.1 j.2
    exact (a.test a _).mpr (h j m).2.1

theorem allows1 (h : GoodList A B L) (R : ZMat d e) (c : ∀ x,R (A x)=B (R x)) :
    (part1 h).Allows (part2 h) R ↔ Across L R := by
  apply (pair_mem h _ ((ClockTrace.fst A B).incl (ClockTrace.snd A B) R c).property).trans
  exact forall_congr' (fun j => forall_congr' (fun _ =>
    (respects1 A B j.1 j.2).test (respects2 A B j.1 j.2) R))

theorem allows2 (h : GoodList A B L) (S : ZMat e d) (c : ∀ x,S (B x)=A (S x)) :
    (part2 h).Allows (part1 h) S ↔ Back L S := by
  apply (pair_mem h _ ((ClockTrace.snd A B).incl (ClockTrace.fst A B) S c).property).trans
  exact forall_congr' (fun j => forall_congr' (fun _ =>
    (respects2 A B j.1 j.2).test (respects1 A B j.1 j.2) S))

#print axioms pairCut
#print axioms allows1
#print axioms allows2
end SFTDimension.Shear

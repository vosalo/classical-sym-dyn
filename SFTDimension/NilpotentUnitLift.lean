import SFTDimension.FilteredRadicalDensity

/-!
For the stationary centralizer ring E, its semisimple quotient need
not have a *ring section* respecting the actual stationary lattice.
The nilpotent radical nevertheless permits every semisimple unit to
lift. The lifted value can be any chosen ring preimage. This gives
the direct quotient route to the finite-image generator theorem.
-/

namespace SFTDimension.FilteredRadical
open Lean.Grind LayerSymbol
variable {E S : Type} [Ring E] [Ring S]

structure Projection (F : Filtration E) where
  read : E → S
  one : read 1=1
  mul : ∀ a b, read (a*b)=read a*read b
  sub : ∀ a b, read (a-b)=read a-read b
  zero : read 0=0
  kernel : ∀ a, read a=0 ↔ (F.N 0).mem a

namespace Projection
variable {F : Filtration E} (P : Projection (S:=S) F)

def units : Map (U E) (U S) where
  apply a := ⟨P.read a.val,P.read a.back,
    by rw [←P.mul,a.l,P.one],by rw [←P.mul,a.r,P.one]⟩
  one := U.ext P.one
  mul a b := U.ext (P.mul _ _)

theorem discrepancy {a b : E} (h : P.read a=P.read b) :
    (F.N 0).mem (a-b) := by
  apply (P.kernel _).mp
  rw [P.sub,h]
  grind

/-- This is a geometric-series construction in the original ring.
Only the supplied inverse pair in the quotient and their actual
ring preimages are needed. Neither a section nor a split lattice
is assumed. -/
def lift (s : U S) (a c : E) (ha : P.read a=s.val) (hc : P.read c=s.back) :
    U E := by
  let p := F.up (P.discrepancy (a:=c*a) (b:=1)
    (by rw [P.mul,hc,ha,s.l,P.one]))
  let q := F.up (P.discrepancy (a:=a*c) (b:=1)
    (by rw [P.mul,ha,hc,s.r,P.one]))
  have hp : p.val=c*a := by dsimp [p]; grind
  have hq : q.val=a*c := by dsimp [q]; grind
  have l : (p.back*c)*a=1 := by rw [Semiring.mul_assoc,←hp,p.l]
  have r : a*(c*q.back)=1 := by rw [←Semiring.mul_assoc,←hq,q.r]
  have e : p.back*c=c*q.back := by
    calc
      _ = (p.back*c)*1 := (Semiring.mul_one _).symm
      _ = (p.back*c)*(a*(c*q.back)) := by rw [r]
      _ = ((p.back*c)*a)*(c*q.back) := (Semiring.mul_assoc _ _ _).symm
      _ = _ := by rw [l,Semiring.one_mul]
  exact ⟨a,p.back*c,l,e ▸ r⟩

@[simp] theorem lift_val (s : U S) (a c : E) (ha : P.read a=s.val) (hc : P.read c=s.back) :
    (P.lift s a c ha hc).val=a := rfl

theorem lift_maps (s : U S) (a c : E) (ha : P.read a=s.val) (hc : P.read c=s.back) :
    P.units.apply (P.lift s a c ha hc)=s :=
  U.ext ha

/-- Every quotient unit lifts if the quotient map is onto. -/
theorem onto_units (surj : ∀ y, ∃ x, P.read x=y) (s : U S) :
    ∃ a : U E, P.units.apply a=s := by
  obtain ⟨a,ha⟩ := surj s.val
  obtain ⟨c,hc⟩ := surj s.back
  exact ⟨P.lift s a c ha hc,P.lift_maps s a c ha hc⟩

/-- Lifting a supplied finite list needs only a choice of ring
preimages for values and inverses, independently for each generator.
No algebraic choice of a semisimple section is required. -/
theorem lift_list (q : List (U S)) (surj : ∀ y, ∃ x, P.read x=y) :
    ∃ s : List (U E), s.map P.units.apply=q := by
  induction q with
  | nil => exact ⟨[],rfl⟩
  | cons u v ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨a,ha⟩ := P.onto_units surj u
    exact ⟨a::s,by simp [ha,hs]⟩

/-- Entire stationary unit group has its finite image captured by
lifts of generators of the semisimple unit group and ordinary
lattice generators in each radical layer. -/
theorem project_data (q : List (U S)) (surj : ∀ y, ∃ x, P.read x=y)
    (generates : ∀ a : U S, Gen q a) :
    ∃ s : List (U E), s.map P.units.apply=q ∧ F.Projects s := by
  obtain ⟨s,hs⟩ := P.lift_list q surj
  refine ⟨s,hs,F.projects_of_image s P.units ?_ ?_⟩
  · intro a h
    apply P.discrepancy
    rw [P.one]
    exact congrArg U.val h
  · intro a
    rw [hs]
    exact generates _

end Projection
#print axioms Projection.lift
#print axioms Projection.project_data
end SFTDimension.FilteredRadical

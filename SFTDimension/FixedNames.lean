import SFTDimension.RelativeNames

/-!
Prescribing the fixed point action of a tracked conjugacy.

A fixed point is a constant loop. A permutation of parallel arrows
can change the name of its loop, but must preserve its base vertex.
If the target has at most one vertex carrying loops, all fixed point
bijections can be prescribed without changing the dimension action.
-/
namespace SFTDimension.PeriodicAction
open Bipartite RenameSG VirtualRange
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

abbrev FixedPoint (A : Mat d d) := {x : Point A // x.shift 1 = x}

/-- This condition includes graphs without loops. -/
def OneLoopVertex (A : Mat d d) : Prop :=
  ∀ a b : Arrow A, a.src = a.dst → b.src = b.dst → a.src = b.src

namespace FixedPoint

theorem constant (x : FixedPoint A) (i : Int) : x.val.word i = x.val.word 0 := by
  simpa [Point.shift] using
    congrArg (fun z : Point A => z.word 0) (OrbitCount.reduce (n:=1) x.property i).symm

theorem loop (x : FixedPoint A) : (x.val.word 0).src = (x.val.word 0).dst := by
  have p := x.val.next 0
  rw [constant x (0+1)] at p
  exact p.symm

theorem letter_injective : Function.Injective (fun x : FixedPoint A => x.val.word 0) := by
  intro x y he
  apply Subtype.ext
  apply Point.ext
  funext i
  exact (constant x i).trans (he.trans (constant y i).symm)

def image (F : BlockIso A B) (x : FixedPoint A) : FixedPoint B :=
  ⟨F.act x.val,(F.period _ 1).mpr x.property⟩

theorem image_injective (F : BlockIso A B) : Function.Injective (image F) := by
  intro x y h
  apply Subtype.ext
  exact (F.left _).symm.trans
    ((congrArg F.inv (congrArg Subtype.val h)).trans (F.left _))

end FixedPoint

/-- The exact condition for a *single* terminal relabeling to prescribe
all fixed points. This test pertains to the given code F. -/
theorem fixedNames_iff (F : BlockIso A B) (f : FixedPoint A → FixedPoint B) :
    (∃ g : Relabel B, ∀ x : FixedPoint A, (code g).act (F.act x.val) = (f x).val) ↔
      Function.Injective f ∧
        ∀ x, ((F.act x.val).word 0).src = ((f x).val.word 0).src := by
  constructor
  · rintro ⟨g,h⟩
    constructor
    · intro x y he
      apply FixedPoint.image_injective F
      apply Subtype.ext
      have eq := (h x).trans ((congrArg Subtype.val he).trans (h y).symm)
      exact ((code g).left _).symm.trans
        ((congrArg (code g).inv eq).trans ((code g).left _))
    · intro x
      rw [← h x]
      exact (g.src _).symm
  · rintro ⟨inj,src⟩
    let D : Arrow B → Arrow B → Prop := fun a b =>
      ∃ x : FixedPoint A, (F.act x.val).word 0 = a ∧ (f x).val.word 0 = b
    have matching : PartialNames D := by
      constructor
      · rintro _ _ ⟨x,rfl,rfl⟩
        exact src x
      · rintro _ _ ⟨x,rfl,rfl⟩
        exact (FixedPoint.loop (FixedPoint.image F x)).symm.trans
          ((src x).trans (FixedPoint.loop (f x)))
      · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
        constructor
        · intro h
          have eq : x = y := FixedPoint.image_injective F
            (FixedPoint.letter_injective h)
          rw [eq]
        · intro h
          have eq : x = y := inj (FixedPoint.letter_injective h)
          rw [eq]
    obtain ⟨g,good⟩ := partialNames_iff.mp matching
    refine ⟨g,fun x => Point.ext (funext fun i => ?_)⟩
    exact good _ _ ⟨x, (FixedPoint.constant (FixedPoint.image F x) i).symm,
      (FixedPoint.constant (f x) i).symm⟩

/-- Across different shifts, any injective prescription on the fixed
points can be made while keeping the given traversal's dimension action,
provided the target has at most one vertex supporting loops. -/
theorem Tracks.prescribeFixed {u : Dim A → Dim B} {φ : Point A → Point B}
    (p : Tracks u φ) (one : OneLoopVertex B) (f : FixedPoint A → FixedPoint B)
    (inj : Function.Injective f) :
    ∃ G : BlockIso A B, Traversal A B u G ∧ ∀ x : FixedPoint A, G.act x.val = (f x).val := by
  obtain ⟨F,t,rfl⟩ := p
  obtain ⟨g,h⟩ := (fixedNames_iff F f).mpr
    ⟨inj,fun x => one _ _ (FixedPoint.loop (FixedPoint.image F x)) (FixedPoint.loop (f x))⟩
  obtain ⟨H,s,eq⟩ := ParallelTraversal.relabel g
  exact ⟨_,t.append s,fun x => (congrFun eq _).trans (h x)⟩

/-- Fixing all fixed points costs no dimension actions in this class.
No mixing or nonemptiness assumption is needed. -/
theorem fixed_relImage_iff (one : OneLoopVertex A) (U : Iso A A) :
    RelImage (fun x => x.shift 1 = x) U ↔ ∃ F : BlockIso A A, Traversal A A U.act F := by
  constructor
  · rintro ⟨F,p,_⟩
    exact ⟨F,p⟩
  · rintro ⟨F,p⟩
    have t : Tracks U.act F.act := ⟨F,p,rfl⟩
    obtain ⟨G,q,h⟩ := t.prescribeFixed one id (fun _ _ he => he)
    exact ⟨G,q,fun x hx => h ⟨x,hx⟩⟩

end SFTDimension.PeriodicAction

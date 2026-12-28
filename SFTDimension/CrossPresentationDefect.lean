import SFTDimension.IntrinsicDefect

/-! Relative congruence defect for comparisons of DIFFERENT normalized
presentations, in a common fixed rank. The source and target quotient
spaces may also differ. This is purely algebraic: a zero-defect
criterion is not asserted for arbitrary dimension isomorphisms. -/
namespace SFTDimension.CrossPresentationDefect
open Whitehead Interpolate PresentationModel Precision IntrinsicDefect
variable {T V W X : Space} {h : Nat}

structure Comparison (P : Presentation V W) (Q : Presentation V X)
    (φ : Hom W X) (h : Nat) where
  L : Auto V
  R : Auto V
  quotient : ∀ x, Q.π (L.f x)=φ (P.π x)
  exact : ∀ x, L.f (P.F x)=Q.F (R.f x)
  lateL : Delayed h L.f
  lateR : Delayed h R.f

namespace Comparison
variable {P : Presentation V W} {Q : Presentation V X} {φ : Hom W X}

def defect (a : Comparison P Q φ h) : Auto (direct V V) := pair a.L a.R.inv

/-- The residual of two comparisons of the same quotient map is an
identity-quotient proof on the target presentation. In particular no
surjectivity or inverse of φ need be supplied as an extra premise. -/
theorem residual (a b : Comparison P Q φ h) :
    ∃ c : HighPair Q h (ident X), c.L=a.L.comp b.L.inv ∧ c.R=a.R.comp b.R.inv := by
  have triv (x : V) : Q.π (a.L.f (b.L.g x))=Q.π x := by
    rw [a.quotient,←b.quotient,b.L.right]
  have exact' (x : V) : a.L.f (b.L.g (Q.F x))=Q.F (a.R.f (b.R.g x)) := by
    have e := b.exact (b.R.g x)
    rw [b.R.right] at e
    have t := congrArg b.L.g.fn e
    rw [b.L.left] at t
    rw [←t,a.exact]
  let c : HighPair Q h (ident X) :=
    { L := a.L.comp b.L.inv
      R := a.R.comp b.R.inv
      lifts := triv
      related := exact'
      lateL := fun x => (a.lateL (b.L.g x)).trans (invDelay b.lateL x)
      lateR := fun x => (a.lateR (b.R.g x)).trans (invDelay b.lateR x) }
  exact ⟨c,rfl,rfl⟩

/-- Lift independence across different normalized presentations. The
algebraic obstruction is attached to the supplied comparison of their
quotients, not to an arbitrary choice of its exact high lift. -/
theorem independent (reg : Regular V) (split : Split T V)
    (a b : Comparison P Q φ h) : Apart T h a.defect b.defect := by
  obtain ⟨c,cl,cr⟩ := residual a b
  have triv (x : V) : Q.π (c.L.f x)=Q.π x := c.lifts x
  have g := trivial_pair reg split Q c.L c.R triv c.related c.lateL
  have gg := g.conj (pair (ident V) a.R.inv)
  unfold Apart defect
  have eq : (pair (ident V) a.R.inv).comp
    ((pair c.L c.R.inv).comp (pair (ident V) a.R.inv).inv) =
       (pair a.L a.R.inv).comp (pair b.L b.R.inv).inv := by
    rw [cl,cr]
    apply auto_ext
    intro x
    change Prod.mk (a.L.f (b.L.g x.1)) (a.R.g (b.R.f (a.R.g (a.R.f x.2)))) =
      Prod.mk (a.L.f (b.L.g x.1)) (a.R.g (b.R.f x.2))
    rw [a.R.left]
  rwa [eq] at gg

/-- Thus zero defect is equivalent for all exact high lifts of this
one quotient map, not just for automorphisms of a common presentation. -/
theorem zero_iff (reg : Regular V) (split : Split T V)
    (a b : Comparison P Q φ h) : Normal T h a.defect ↔ Normal T h b.defect := by
  constructor
  · intro an
    have f := (independent reg split b a).trans (show Apart T h a.defect (ident _) from by
      unfold Apart
      rwa [show a.defect.comp (ident _).inv=a.defect from auto_ext (fun _=>rfl)])
    unfold Apart at f
    rwa [show b.defect.comp (ident _).inv=b.defect from auto_ext (fun _=>rfl)] at f
  · intro bn
    have f := (independent reg split a b).trans (show Apart T h b.defect (ident _) from by
      unfold Apart
      rwa [show b.defect.comp (ident _).inv=b.defect from auto_ext (fun _=>rfl)])
    unfold Apart at f
    rwa [show a.defect.comp (ident _).inv=a.defect from auto_ext (fun _=>rfl)] at f

/-- The same inert right block is placed in both endpoint lifts. This
keeps the original quotient map and the exact cross-presentation equation. -/
theorem exact_balanced (a : Comparison P Q φ h) :
    let L := pair a.L a.R.inv
    let R := pair a.R a.R.inv
    (∀ x, Q.stable.π (L.f x)=φ (P.stable.π x)) ∧
      (∀ x, L.f (P.stable.F x)=Q.stable.F (R.f x)) := by
  intro L R
  exact ⟨fun x=>a.quotient x.1,fun x=>Prod.ext (a.exact x.1) rfl⟩

/-- ONE zero-defect assertion, plus the high-lift property, yields
both delayed word certificates after a fixed doubling and one spare.
This removes the need to check independently two endpoint classes. -/
theorem word_endpoints (reg : Regular V) (split : Split T V)
    (a : Comparison P Q φ h) (zero : Normal T h a.defect) {m : Nat}
    (deep : 2*m+2≤h) :
    ∃ L R : Auto (direct V V),
      (∀ x, Q.stable.π (L.f x)=φ (P.stable.π x)) ∧
      (∀ x, L.f (P.stable.F x)=Q.stable.F (R.f x)) ∧
      LateWord T (m+1) L ∧ LateWord T (m+1) R := by
  obtain ⟨eq,rel⟩ := a.exact_balanced
  exact ⟨_,_,eq,rel,zero.word deep,(diagonal reg split a.lateR).word deep⟩

end Comparison
#print axioms Comparison.independent
#print axioms Comparison.zero_iff
#print axioms Comparison.word_endpoints
end SFTDimension.CrossPresentationDefect

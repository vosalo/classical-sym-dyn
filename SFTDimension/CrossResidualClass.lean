import SFTDimension.CrossPresentationDefect

/-! Relative defects for different quotient maps: the difference is the
same-presentation defect of their quotient difference, not another
independent cross obstruction. -/
namespace SFTDimension.CrossResidualClass
open Whitehead Precision Interpolate IntrinsicDefect CrossPresentationDefect
variable {T V W X : Space} {h : Nat}
variable {P : Presentation V W} {Q : Presentation V X} {φ χ : Hom W X} {ψ : Hom X W}

/-- Cross residual on the target, inducing φψ for comparisons inducing
φ and χ; ψ is the inverse of χ on its domain. -/
def difference (a : Comparison P Q φ h) (b : Comparison P Q χ h)
    (left : ∀ x, ψ (χ x)=x) : Comparison Q Q (φ.comp ψ) h where
  L := a.L.comp b.L.inv
  R := a.R.comp b.R.inv
  quotient x := by
    change Q.π (a.L.f (b.L.g x))=φ (ψ (Q.π x))
    rw [a.quotient]
    have p := congrArg ψ.fn (b.quotient (b.L.g x))
    rw [b.L.right,left] at p
    rw [p]
  exact x := by
    change a.L.f (b.L.g (Q.F x))=Q.F (a.R.f (b.R.g x))
    have e := b.exact (b.R.g x)
    rw [b.R.right] at e
    have t := congrArg b.L.g.fn e
    rw [b.L.left] at t
    rw [←t,a.exact]
  lateL x := (a.lateL (b.L.g x)).trans (invDelay b.lateL x)
  lateR x := (a.lateR (b.R.g x)).trans (invDelay b.lateR x)

/-- The cross defect distinction is exactly the target automorphism's
own normal-class obstruction. Conjugation by the lower block just fixes
multiplication order in the inverse right factor. -/
theorem difference_iff (a : Comparison P Q φ h) (b : Comparison P Q χ h)
    (left : ∀ x, ψ (χ x)=x) :
    Normal T h (difference a b left).defect ↔ Apart T h a.defect b.defect := by
  let c := difference a b left
  let D := pair (ident V) a.R.inv
  have eq : D.comp (c.defect.comp D.inv)=a.defect.comp b.defect.inv := by
    apply auto_ext
    intro x
    change Prod.mk (a.L.f (b.L.g x.1)) (a.R.g (b.R.f (a.R.g (a.R.f x.2)))) =
      Prod.mk (a.L.f (b.L.g x.1)) (a.R.g (b.R.f x.2))
    rw [a.R.left]
  unfold Apart
  constructor
  · intro z
    have r := Normal.conj z D
    rwa [eq] at r
  · intro z
    have r := Normal.conj z D.inv
    have inv : D.inv.comp ((a.defect.comp b.defect.inv).comp D.inv.inv)=c.defect := by
      rw [←eq]; apply auto_ext; intro x
      change D.g (D.f (c.defect.f (D.g (D.f x))))=c.defect.f x
      rw [D.left,D.left]
    rwa [inv] at r

/-- Consequently a zero-defect base isomorphism removes the relative
ambiguity: another cross map has zero defect iff its target quotient
difference with that base map has zero intrinsic defect. -/
theorem zero_iff_of_base (a : Comparison P Q φ h) (b : Comparison P Q χ h)
    (left : ∀ x, ψ (χ x)=x) (base : Normal T h b.defect) :
    Normal T h a.defect ↔ Normal T h (difference a b left).defect := by
  rw [difference_iff]
  change Normal T h a.defect ↔ Normal T h (a.defect.comp b.defect.inv)
  constructor
  · intro z; exact z.mul base.inv
  · intro z
    have p := z.mul base
    have eq : (a.defect.comp b.defect.inv).comp b.defect=a.defect := by
      apply auto_ext; intro x
      change a.defect.f (b.defect.g (b.defect.f x))=a.defect.f x
      rw [b.defect.left]
    rwa [eq] at p

#print axioms difference_iff
#print axioms zero_iff_of_base
end SFTDimension.CrossResidualClass

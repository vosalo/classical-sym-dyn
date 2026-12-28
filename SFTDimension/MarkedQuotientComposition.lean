import SFTDimension.MarkedQuotientCharts
import SFTDimension.MarkedSupplierCompiler

/-! Composition at one clock of specified marked free
lifts and actual endpoint codes. Supports a common stably enlarged
polynomial board and arbitrary private unit rank at each endpoint. -/
namespace SFTDimension.MarkedQuotientComposition
open Whitehead PresentationModel MergeRouteAction WeightedTableDet
open MarkedQuotientPadding MarkedQuotientCharts PlaqueAction FreePolynomialMatrix
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {a b c d n : Nat}
variable {A : SFTDimension.Mat a a} {B : SFTDimension.Mat b b}
variable {C : SFTDimension.Mat c c} {D : SFTDimension.Mat d d}

theorem canonical_flip_left (f : BlockIso A B) (x : Dim A) :
    canonical f.flip (canonical f x)=x := by
  have t := canonical_tracks (f.thenIso f.flip)
  have e : (f.thenIso f.flip).act=(BlockIso.ident A).act := funext f.left
  rw [e] at t
  have h := (canonical_eq t).symm.trans (canonical_ident A)
  rw [canonical_comp] at h
  exact congrFun h x

theorem canonical_flip_right (f : BlockIso A B) (x : Dim B) :
    canonical f (canonical f.flip x)=x := canonical_flip_left f.flip x

/-- An endpoint chart is an actual block conjugacy and its chosen
invertible integral free lift. All endpoints share the same polynomial
rank n but may have entirely different private unit graph ranks. -/
structure Link (p : Hom (Free n) (limit A)) (q : Hom (Free n) (limit B)) where
  code : BlockIso A B
  auto : Auto (Free n)
  lifts : Carries p q (dimHom (canonical code) (canonical_morphism code)) auto.f

namespace Link
variable {p : Hom (Free n) (limit A)} {q : Hom (Free n) (limit B)}
variable {r : Hom (Free n) (limit C)}

def flip (L : Link p q) : Link q p where
  code := L.code.flip
  auto := L.auto.inv
  lifts := Carries.inv (u:=dimHom (canonical L.code) (canonical_morphism L.code)) L.auto (canonical_flip_left L.code) L.lifts

def comp (L : Link p q) (R : Link q r) : Link p r where
  code := L.code.thenIso R.code
  auto := R.auto.comp L.auto
  lifts := by
    intro x
    change r (R.auto.f (L.auto.f x))=canonical (L.code.thenIso R.code) (p x)
    rw [canonical_comp,Function.comp_apply, R.lifts,L.lifts]
    rfl

end Link

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Pull a marked positive trace back to its original endpoints.
The numeric equality is a full polynomial matrix equality, not merely
equality of the products on a finite periodic skeleton. -/
theorem descend (p : Hom (Free n) (limit A)) (q : Hom (Free n) (limit B))
    (p' : Hom (Free n) (limit C)) (q' : Hom (Free n) (limit D))
    (α : Link p p') (β : Link q q')
    (u : Hom (limit A) (limit B)) (L : Hom (Free n) (Free n))
    (known : Carries p q u L) (onto : Function.Surjective p)
    (g : BlockIso C D) (G : Hom (Free n) (Free n))
    (actual : Carries p' q' (dimHom (canonical g) (canonical_morphism g)) G)
    (eq : readK (K:=K) G=compose (readK (K:=K) β.auto.f)
      (compose (readK (K:=K) L) (readK (K:=K) α.auto.g))) :
    ∀ x, canonical (α.code.thenIso (g.thenIso β.code.flip)) x=u x := by
  have e : G=β.auto.f.comp (L.comp α.auto.g) := by
    apply free_eq_of_readK (K:=K)
    rw [readK_comp,readK_comp]
    exact eq
  intro x
  obtain ⟨z,rfl⟩:=onto x
  rw [canonical_comp,canonical_comp,Function.comp_apply,Function.comp_apply]
  have h1 := α.lifts z
  change p' (α.auto.f z)=canonical α.code (p z) at h1
  rw [←h1]
  have h2 := actual (α.auto.f z)
  change q' (G (α.auto.f z))=canonical g (p' (α.auto.f z)) at h2
  rw [←h2,e,Hom.comp_fn,Hom.comp_fn,α.auto.left]
  have h3:=β.lifts (L z)
  change q' (β.auto.f (L z))=canonical β.code (q (L z)) at h3
  rw [h3,canonical_flip_left,known]

/-- For numerical polynomial charts it is enough to identify their
forward and reverse free matrices. Equal numerical matrices over the
ordered scalar field are equal integral free maps. -/
theorem auto_of_reads (L R : Hom (Free n) (Free n))
    (left : compose (readK (K:=K) R) (readK (K:=K) L)=I)
    (right : compose (readK (K:=K) L) (readK (K:=K) R)=I) :
    ∃ U : Auto (Free n),U.f=L ∧ U.g=R := by
  rw [←readK_comp,←readK_identity] at left right
  exact ⟨⟨L,R,fun x=>congrArg (fun h : Hom (Free n) (Free n)=>h x)
    (free_eq_of_readK left),
    fun x=>congrArg (fun h : Hom (Free n) (Free n)=>h x)
    (free_eq_of_readK right)⟩,rfl,rfl⟩

#print axioms canonical_flip_left
#print axioms Link.comp
#print axioms descend
end
end SFTDimension.MarkedQuotientComposition

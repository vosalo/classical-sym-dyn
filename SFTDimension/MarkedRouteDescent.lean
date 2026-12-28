import SFTDimension.MarkedQuotientComposition

/-! Retain the actual integral lift after descending
through endpoint charts, including a change of polynomial rank.
No polynomiality witness for an arbitrarily chosen analytic trace
product is needed: the integral lift comes from the actual route. -/
namespace SFTDimension.MarkedRouteDescent
open Whitehead PresentationModel Stream FreePolynomialMatrix
open MarkedQuotientPadding MarkedQuotientCharts MarkedQuotientComposition
open PlaqueAction WeightedTableDet
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {a b c d n k : Nat}
variable {A : SFTDimension.Mat a a} {B : SFTDimension.Mat b b}
variable {C : SFTDimension.Mat c c} {D : SFTDimension.Mat d d}

theorem insert_gen (f : Fin k→Fin n) (inj : Function.Injective f) (j : Fin k) :
    insert f (gen j)=gen (f j) := by
  apply PresentationModel.ext
  intro t; funext i
  by_cases on : ∃ q,f q=i
  · obtain ⟨i,rfl⟩:=on
    change (insert f (gen j)).atN t (f i)=(gen (f j)).atN t (f i)
    rw [insert_inside f inj,gen_coeff,gen_coeff]
    simp only [inj.eq_iff]
  · change (insert f (gen j)).atN t i=(gen (f j)).atN t i
    rw [insert_outside _ _ _ _ on,gen_coeff]
    have ne : i ≠ f j := fun e => on ⟨j,e.symm⟩
    simp [ne]

/-- Retract the actual integral free lift along a specified coordinate
embedding. It is not a new selected solution of a matrix equation. -/
def restrict (f : Fin k→Fin n) (M : Hom (Free n) (Free n)) : Hom (Free k) (Free k) :=
  (project f).comp (M.comp (insert f))

theorem restrict_read (f : Fin k→Fin n) (inj : Function.Injective f)
    (M : Hom (Free n) (Free n)) (i j : Fin k) (t : Nat) :
    readK (K:=K) (restrict f M) i j t=readK (K:=K) M (f i) (f j) t := by
  change (((M (insert f (gen j))).atN t (f i):Int):K)=((M (gen (f j))).atN t (f i):K)
  rw [insert_gen f inj]

theorem restrict_read_of_pad (f : Fin k→Fin n) (inj : Function.Injective f)
    (M : Hom (Free n) (Free n)) (u : AnalyticMatrix.M K k)
    (e : readK (K:=K) M=ActiveBoard.pad f u) :
    readK (K:=K) (restrict f M)=u := by
  funext i j t
  rw [restrict_read f inj M,e,ActiveBoard.pad_inside f inj]

theorem restrict_carries (f : Fin k→Fin n) (inj : Function.Injective f)
    {p : Hom (Free k) (limit A)} {q : Hom (Free k) (limit B)}
    {u : Hom (limit A) (limit B)} {M : Hom (Free n) (Free n)}
    (h : Carries (p.comp (project f)) (q.comp (project f)) u M) :
    Carries p q u (restrict f M) := by
  intro x
  have t := h (insert f x)
  change q (project f (M (insert f x)))=u (p (project f (insert f x))) at t
  rw [project_insert f inj] at t
  exact t

variable {p : Hom (Free n) (limit A)} {q : Hom (Free n) (limit B)}
variable {r : Hom (Free n) (limit C)} {s : Hom (Free n) (limit D)}

/-- Physical route between concrete endpoint charts, preserving its
chosen lift; the returned lift is the exact composition β⁻¹ G α. -/
def pullback (α : Link p r) (β : Link q s) (G : Hom (Free n) (Free n)) :=
  β.auto.g.comp (G.comp α.auto.f)

theorem pullback_carries (α : Link p r) (β : Link q s)
    (g : BlockIso C D) (G : Hom (Free n) (Free n))
    (h : Carries r s (dimHom (canonical g) (canonical_morphism g)) G) :
    Carries p q (dimHom (canonical (α.code.thenIso (g.thenIso β.code.flip))) (canonical_morphism _))
      (pullback α β G) := by
  intro x
  have l := β.flip.lifts (G (α.auto.f x))
  change q (β.auto.g (G (α.auto.f x)))=canonical β.code.flip (s (G (α.auto.f x))) at l
  change q (β.auto.g (G (α.auto.f x)))=canonical (α.code.thenIso (g.thenIso β.code.flip)) (p x)
  rw [l,h (α.auto.f x),α.lifts x,canonical_comp,canonical_comp]
  rfl

theorem readK_inverse (U : Auto (Free n)) :
    compose (readK (K:=K) U.g) (readK U.f)=I ∧
    compose (readK (K:=K) U.f) (readK U.g)=I := by
  have le : U.g.comp U.f=Hom.ident (Free n) := Comparison.hom_ext U.left
  have ri : U.f.comp U.g=Hom.ident (Free n) := Comparison.hom_ext U.right
  constructor
  · rw [←readK_comp,le,readK_identity]
  · rw [←readK_comp,ri,readK_identity]

theorem pullback_read (α : Link p r) (β : Link q s)
    (G : Hom (Free n) (Free n)) (U : AnalyticMatrix.M K n)
    (h : readK (K:=K) G=compose (readK β.auto.f) (compose U (readK α.auto.g))) :
    readK (K:=K) (pullback α β G)=U := by
  unfold pullback
  rw [readK_comp,readK_comp,h]
  rw [mul_assocM (readK β.auto.f) (compose U (readK α.auto.g)) (readK α.auto.f),
    mul_assocM U (readK α.auto.g) (readK α.auto.f),(readK_inverse α.auto).1,right_id,
    ←mul_assocM,(readK_inverse β.auto).1,left_id]

/-- End-to-end local descent with literal coordinate padding. The
non-square quotient comparisons are built from the canonical padding
codes, not guessed by comparing presentation matrices. -/
theorem pullback_restrict
    (f : Fin k→Fin n) (inj : Function.Injective f)
    {p0 : Hom (Free k) (limit A)} {q0 : Hom (Free k) (limit B)}
    (α : Link (p0.comp (project f)) r) (β : Link (q0.comp (project f)) s)
    (g : BlockIso C D) (G : Hom (Free n) (Free n))
    (h : Carries r s (dimHom (canonical g) (canonical_morphism g)) G)
    (u : AnalyticMatrix.M K k)
    (mark : readK (K:=K) G=compose (readK β.auto.f) (compose (ActiveBoard.pad f u) (readK α.auto.g))) :
    ∃ (l : BlockIso A B) (L : Hom (Free k) (Free k)),
      readK (K:=K) L=u ∧
      Carries p0 q0 (dimHom (canonical l) (canonical_morphism l)) L := by
  let l := α.code.thenIso (g.thenIso β.code.flip)
  let M := pullback α β G
  let L := restrict f M
  refine ⟨l,L,restrict_read_of_pad f inj M u (pullback_read α β G _ mark),?_⟩
  exact restrict_carries f inj (pullback_carries α β g G h)

#print axioms pullback_restrict
end
end SFTDimension.MarkedRouteDescent

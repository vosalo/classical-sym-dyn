import SFTDimension.NormalizedPresentationDet
import SFTDimension.WeightedCountPresentation
import SFTDimension.RankTiling
import SFTDimension.CappedCommonModel
import SFTDimension.ShortCycleTable

/-! Exact determinant transport through time-one named weighted routes.
Neither a positive Perron root, nor primitivity, nor equal ranks, nor
positive comparison moves are hypotheses. -/
namespace SFTDimension.WeightedTableDet
open Whitehead PresentationModel Precision Stream Interpolate
open FreePolynomialMatrix WeightedPresentation Rectangle MergeRouteAction
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {d e : Nat} {A : Counts d} {B : Counts e}
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem read_weighted (D : Data (lab A)) (good : Good A) :
    readK (K:=K) (weighted D).F=MarkedBorder.logicalPresentation A := by
  funext i j n
  cases n with
  | zero =>
    change ((relation D (WeightedPresentation.e j)).atN 0 i : K)=_
    rw [weighted_coefficient_zero]
    unfold MarkedBorder.logicalPresentation sub add neg I identity
    change (((if j=i then (1:Int) else 0):Int):K)=
      (if i=j then SeriesInverse.unit K else fun _=>0) 0 + -(0:K)
    by_cases q : i=j
    · simp [q,SeriesInverse.unit,Ring.intCast_one,AddCommGroup.neg_zero,add_zero]
    · simp [q,Ne.symm q,Ring.intCast_zero,AddCommGroup.neg_zero,add_zero]
  | succ n =>
    change ((relation D (WeightedPresentation.e j)).atN (n+1) i : K)=_
    rw [weighted_coefficient_positive D j i n good,Ring.intCast_neg]
    unfold MarkedBorder.logicalPresentation sub add neg I identity
    change -(A ⟨j,i,n⟩:K) =
      (if i=j then SeriesInverse.unit K else fun _=>0) (n+1) + -(if True then (A ⟨j,i,n⟩:K) else 0)
    by_cases q : i=j <;> simp [q,SeriesInverse.unit,AddCommMonoid.zero_add]

def finiteData (A : Counts d) (f : IsolateShort.FiniteTable A) : Data (lab A) :=
  Data.ofList (lab A) (UnitPhase.letters A (Classical.choose f))
    (UnitPhase.mem_letters (Classical.choose_spec f)) (Classical.choose f)
    (UnitPhase.letter_bound (Classical.choose_spec f))

def dimHom {r s : Nat} {X : SFTDimension.Mat r r} {Y : SFTDimension.Mat s s}
    (f : Dim X → Dim Y) (h : Morphism f) :
    Hom (limit X) (limit Y) where
  fn := f
  add := h.add
  time := h.delay_eq

theorem dim_invariant (D : Data (lab A)) (J : Data (lab B))
    (goodA : Good A) (goodB : Good B)
    (U : SFTDimension.Iso D.graph J.graph) :
    det (MarkedBorder.logicalPresentation (K:=K) A)=
      det (MarkedBorder.logicalPresentation B) := by
  rw [←read_weighted D goodA,←read_weighted J goodB]
  exact NormalizedPresentationDet.invariant _ _
    (dimHom U.act U.forward) (dimHom U.inv U.backward) U.left U.right

theorem invariant (goodA : Good A) (goodB : Good B)
    (fA : IsolateShort.FiniteTable A) (fB : IsolateShort.FiniteTable B)
    (f : RankTiling.Iso (lab A) (lab B)) :
    det (MarkedBorder.logicalPresentation (K:=K) A)=
      det (MarkedBorder.logicalPresentation B) := by
  let D := finiteData A fA
  let J := finiteData B fB
  obtain ⟨U,_⟩ := RankTiling.tracked D.V D.N J.V J.N f D.bound J.bound D.extra J.extra
  exact dim_invariant D J goodA goodB U

#print axioms invariant
end
end SFTDimension.WeightedTableDet

namespace SFTDimension.WeightedTableDet
open Rectangle MergeRouteAction IsolateShort
open Whitehead PresentationModel Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat}

/-- Use the very subdivision appearing in ShortCycleTable.unitIso. -/
def unitData (A : SFTDimension.Mat d d) : Data (lab (ShortCycleTable.unit A)) :=
  let S:=ShortCycleTable.unitSubdivision A
  ⟨S.names,S.vertices,S.cutoff,UnitPhase.letter_bound S.finite⟩

theorem unit_invariant {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
    (U : SFTDimension.Iso A B) :
    det (MarkedBorder.logicalPresentation (K:=K) (ShortCycleTable.unit A))=
      det (MarkedBorder.logicalPresentation (ShortCycleTable.unit B)) := by
  obtain ⟨V,_⟩ := TrackedWindows.all_traversal (ShortCycleTable.unitIso A)
  obtain ⟨W,_⟩ := TrackedWindows.all_traversal (ShortCycleTable.unitIso B)
  let V' : SFTDimension.Iso A (unitData A).graph := V
  let W' : SFTDimension.Iso B (unitData B).graph := W
  exact dim_invariant (unitData A) (unitData B)
    (ShortCycleTable.unit_good A) (ShortCycleTable.unit_good B)
    ((V'.flip.thenIso U).thenIso W')

theorem pad_invariant {A : Counts d} (good : Good A) (finite : FiniteTable A) (h : d≤e) :
    det (MarkedBorder.logicalPresentation (K:=K) (RankTiling.pad A e))=
      det (MarkedBorder.logicalPresentation A) := by
  symm
  exact invariant good (RankTiling.pad_good good) finite (RankTiling.pad_finite finite)
    (RankTiling.padding h)

#print axioms unit_invariant
#print axioms pad_invariant
end
end SFTDimension.WeightedTableDet

import SFTDimension.PackedDefectEquivalence

/-! Stable relative membership is unchanged by finite identity padding,
without any fixed-rank elementary word hypothesis. -/
namespace SFTDimension.PackedStablePadding
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open SeriesInverse SeriesDeterminant Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open StableWeightedNormal StableComparisonInvariant PackedDefectEquivalence
open ActiveBoard Rectangle PerronAppendWord
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {r : {x : K // 0≤x}}

theorem heq_append {a b : Nat} {U : AnalyticMatrix.Unit K a r} {V : AnalyticMatrix.Unit K b r}
    (h : a=b) (e : HEq U V) : HEq (appendUnit U) (appendUnit V) := by
  subst b
  cases eq_of_heq e
  rfl

theorem padUnit_assoc (U : AnalyticMatrix.Unit K d r) (s t : Nat) :
    HEq (padUnit (padUnit U s) t) (padUnit U (s+t)) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    change HEq (appendUnit (padUnit (padUnit U s) t))
      (appendUnit (padUnit U (s+t)))
    exact heq_append (Nat.add_assoc d s t) ih

def At0 (n : Nat) {a : Nat} (U : AnalyticMatrix.Unit K a r) : Prop :=
  ∃ x : W (Fin a), Rel n false x 1 ∧ OrderedWordEndpoint.readW r x=U

theorem At0_heq {a b : Nat} {U : AnalyticMatrix.Unit K a r} {V : AnalyticMatrix.Unit K b r}
    (h : a=b) (e : HEq U V) : At0 n U ↔ At0 n V := by
  subst b
  cases eq_of_heq e
  rfl

theorem At_pad (U : AnalyticMatrix.Unit K d r) (s t : Nat) :
    At n (padUnit U s) t ↔ At n U (s+t) :=
  At0_heq (Nat.add_assoc d s t) (padUnit_assoc U s t)

theorem stable_pad (U : AnalyticMatrix.Unit K d r) (s : Nat) :
    Stable n (padUnit U s) ↔ Stable n U := by
  constructor
  · intro ⟨t,h⟩
    exact ⟨s+t,(At_pad U s t).mp h⟩
  · intro ⟨t,h⟩
    exact ⟨t,(At_pad U s t).mpr (StableComparisonClosure.At.extend (by omega) h)⟩

theorem defect_stable_iff (L R : Auto (Stream.M d)) (h : Delayed (n+1) R.f) :
    Stable n (readUnit (packedAuto (pair L R.inv)) r) ↔ Stable n (readUnit (L.comp R.inv) r) := by
  rw [block_equivalence L R h,packed_pad_unit,stable_pad]

#print axioms stable_pad
#print axioms defect_stable_iff
end SFTDimension.PackedStablePadding

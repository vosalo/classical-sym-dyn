import SFTDimension.AbsoluteFixedBridge
import SFTDimension.AbsoluteSeparateConstant
import SFTDimension.AbsoluteModularShortening

/-! Unconditional normalized elementary generation over Z[t] in
rank at least five. All stable generation, rank descent, and the
arithmetic shortening theorem have been discharged internally. -/
namespace SFTDimension.AbsoluteFinalBridge
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open SeriesInverse SeriesDeterminant Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open StableWeightedNormal AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra
open AbsoluteRowStability AbsoluteReductionChoices AbsoluteShorteningMonotone AbsoluteFixedBridge
open AbsoluteShorteningArithmetic AbsoluteModularShortening AbsoluteSeparateConstant
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem shortening_four : Shortening 4 :=
  shortening_of_arithmetic modular_shortening_two separateConstant_four

theorem normalized_elem {d : Nat} (hd : 5≤d) {A : PM d}
    (p : Polynomial A) (deep : DeepMatrix 1 A) (dt : det A=SeriesInverse.unit Int) :
    Elem A := normalized_fixed_elem shortening_four hd p deep dt

/-- Fixed rank; no spare coordinates, no stabilization, no hypothesis
other than finite polynomial support, constant term I, determinant 1
and the rank bound. -/
theorem normalized_atRank_five {d : Nat} (hd : 5≤d) : NormalizedAtRank d :=
  normalized_atRank shortening_four hd

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r : {x : K // 0≤x}}

theorem read_word_five (hd : 5≤d) (A : Auto (Stream.M d)) (h : Whitehead.Delayed 1 A.f) :
    ∃ x : W (Fin d),OrderedWordEndpoint.readW r x=readUnit A r :=
  read_fixed_word (normalized_atRank_five hd) A h

theorem balanced_word_five {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (hl : 1≤l) (hd : 5≤d+d) :
    ∃ x : LayerSymbol.Poly.W (Fin (d+d)),OrderedWordEndpoint.readW r x =
      readUnit (packedAuto (pair b.L b.R.inv)) r :=
  balanced_fixed_word b hl (normalized_atRank_five hd)

#print axioms shortening_four
#print axioms normalized_elem
#print axioms normalized_atRank_five
#print axioms balanced_word_five
end SFTDimension.AbsoluteFinalBridge

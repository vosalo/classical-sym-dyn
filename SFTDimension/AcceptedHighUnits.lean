import SFTDimension.StableComparisonInvariant
namespace SFTDimension.AcceptedHighUnits
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint RankFreeWeightedRounding AnalyticSpareBounds
open AsymmetricGridRounding (WM)
open Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint WeightedCrossLift
open StreamComparisonMatrix WeightedComparisonUnits FreePolynomialMatrix
open Rectangle MarkedBorder StabilizedPaidShape UniformActualCompiler
open ExactBalancedCompiler PackedHighComparison StableWeightedNormal
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a : Nat} {r : {x : K // 0≤x}}
variable {W X : Space} {P : Presentation (Stream.M d) W} {Q : Presentation (Stream.M d) X}
variable {φ : Hom W X} {ψ : Hom X W}
abbrev PC (P : Presentation (Stream.M d) W) (Q : Presentation (Stream.M d) X) (φ : Hom W X) (h : Nat) :=
  Comparison (packedPres (d:=d) (e:=d) P.stable) (packedPres (d:=d) (e:=d) Q.stable) φ h
theorem accepted (A B : Counts d) (w : Fin d→Nat) (D : Nat)
    (pa : readK (K:=K) P.F=logicalPresentation A) (qb : readK (K:=K) Q.F=logicalPresentation B)
    (left : ∀x,ψ (φ x)=x) (right : ∀x,φ (ψ x)=x)
    (bound : ∀i,2*a+w i≤D)
    (late : WM (fun _=>0) w (2*a) (sub (logicalPresentation (K:=K) A) (logicalPresentation B)))
    (initial : PC P Q φ (2*a))
    (zero : Stable (2*a-1) (readUnit (packedAuto initial.defect) r))
    (tr : Triple (Fin (quad d))) (order : StableFullOrder tr (2*a-1))
    (absolute : ∀ b : PC P Q φ (2*a), ∃ x : LayerSymbol.Poly.W (Fin (quad d)),
      OrderedWordEndpoint.readW r x=readUnit (packedAuto b.defect) r)
    (arch : Arch K) {c : K} (ha : 0<a)
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1) :
    ∃ b : PC P Q φ (2*a),
    let U := appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.L b.R.inv)) r)))
    let V := appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.R b.R.inv)) r)))
    compose (threePad (K:=K) B) V.f=compose U.f (threePad A) ∧
    WDeep (threeWeights w) (a+a) U ∧ WDeep (threeWeights w) (a+a) V ∧
    PolyUnit U ∧ PolyUnit V ∧ Generated a (threeWeights w) U ∧ Generated a (threeWeights w) V := by
  have t : WM (fun _=>0) w (2*a) (sub (readK (K:=K) P.F) (readK Q.F)) := by rwa [pa,qb]
  obtain ⟨b,bl,br⟩:=high_lift w D left right bound t
  obtain ⟨x,xe⟩:=absolute initial
  obtain ⟨y,ye⟩:=absolute b
  have z : Stable (2*a-1) (readUnit (packedAuto b.defect) r) :=
    StableComparisonInvariant.independent (show 0<2*a by omega) initial b tr order x y xe ye zero
  have pe : readK (K:=K) (packedPres (d:=d) (e:=d) P.stable).F =
      ActiveBoard.pad (inc (le2 d)) (logicalPresentation A) := by rw [read_packed,pa]
  have qe : readK (K:=K) (packedPres (d:=d) (e:=d) Q.stable).F =
      ActiveBoard.pad (inc (le2 d)) (logicalPresentation B) := by rw [read_packed,qb]
  have reg : Regular (Stream.M (d+d)) := regularBasis (PresentationModel.basis (Z (d+d)))
  have split : Split Stream.T (Stream.M (d+d)) :=
    split_identity (PresentationModel.basis (Z (d+d))) (PresentationModel.basis (Z 1))
  exact ⟨b,exact_units b w A B pe qe tr order arch ha (Nat.le_refl _) reg split z ⟨y,ye⟩ bl br rp rl rc tiny⟩

#print axioms accepted
end SFTDimension.AcceptedHighUnits

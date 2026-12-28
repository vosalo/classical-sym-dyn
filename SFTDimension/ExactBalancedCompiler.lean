import SFTDimension.UniformCappedPair
import SFTDimension.StableWeightedNormal

/-! The exact algebraic high-word certificate has exactly the shape
used by the physical compiler, with the same three identity slots.
All stable/full-order and fixed-rank elementarity hypotheses remain
explicit. -/
namespace SFTDimension.ExactBalancedCompiler
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open WeightedPerronPaths WeightedJetNormal PerronAppendWord
open PerronAppend
open SeriesInverse SeriesDeterminant WeightedNormalEndpoint RankFreeWeightedRounding AnalyticSpareBounds
open AsymmetricGridRounding (WM)
open Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint WeightedCrossLift
open StreamComparisonMatrix WeightedComparisonUnits FreePolynomialMatrix
open Rectangle MarkedBorder StabilizedPaidShape UniformActualCompiler
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a l : Nat} {r : {x : K // 0≤x}}

def le2 (d : Nat) : d≤d+d := by omega

theorem packed_three {W : Space} (P : Presentation (Stream.M (d+d)) W) (A : Counts d)
    (eq : readK (K:=K) P.F=ActiveBoard.pad (inc (le2 d)) (logicalPresentation A)) :
    appendSlot (appendSlot (appendSlot (readK (K:=K) (packedPres (d:=d+d) (e:=d+d) P.stable).F))) =
      threePad A := by
  rw [PackedIdentityShape.stable_read_old P _ (le2 d) eq]
  simp only [PackedIdentityShape.append_pad_old]
  rfl

theorem packed_unit_deep {b : Nat} (H : Fin b→Nat) (U : Auto (square (Stream.M b)))
    (ha : 0<a)
    (cols : ColumnDelay (PresentationModel.basis (Z b)) (fun j=>2*a+H j) U) :
    WDeep (pad3Weights (Fin.addCases H H)) (a+a)
      (appendUnit (appendUnit (appendUnit (readUnit (packedAuto U) r)))) := by
  have late : Delayed 1 (packedAuto U).f := by
    change ∀ x,Cong 1 ((packedAuto U).f x) ((Hom.ident (Stream.M (b+b))) x)
    apply congr_basis (PresentationModel.basis (Z (b+b)))
    intro j
    have e:=packed_column_late cols j
    apply weakenCong (b:=Fin.addCases (fun j=>2*a+H j) (fun j=>2*a+H j) j) _ e
    cases j using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right] <;> omega
  have ww : WM (fun _=>0) (Fin.addCases H H) (a+a) (sub (readUnit (packedAuto U) r).f I) := by
    rw [←show 2*a=a+a by omega]
    exact read_weight cols
  refine ⟨append_weighted _ 0 (append_weighted _ 0 (append_weighted _ 0 ww)),?_⟩
  change det (appendSlot (appendSlot (appendSlot (readUnit (packedAuto U) r).f)))=unit K
  simp only [append_det]
  exact readUnit_det _ _ late

theorem packed_unit_poly {b : Nat} (U : Auto (square (Stream.M b))) :
    PolyUnit (appendUnit (appendUnit (appendUnit (readUnit (packedAuto U) r)))) := by
  apply append_polyUnit
  apply append_polyUnit
  apply append_polyUnit
  exact ⟨readK_poly _,readK_poly _,readK_integral _,readK_integral _⟩

theorem exact_units {W X : Space} {P : Presentation (Stream.M (d+d)) W}
    {Q : Presentation (Stream.M (d+d)) X} {φ : Hom W X}
    (b : Comparison P Q φ l) (w : Fin d→Nat)
    (A B : Counts d)
    (pe : readK (K:=K) P.F=ActiveBoard.pad (inc (le2 d)) (logicalPresentation A))
    (qe : readK (K:=K) Q.F=ActiveBoard.pad (inc (le2 d)) (logicalPresentation B))
    (tr : Triple (Fin (quad d))) (order : StableFullOrder tr (l-1))
    (arch : Arch K) {c : K} (ha : 0<a) (al : 2*a≤l)
    (reg : Regular (Stream.M (d+d))) (split : Split Stream.T (Stream.M (d+d)))
    (zero : StableWeightedNormal.Stable (l-1) (readUnit (packedAuto (pair b.L b.R.inv)) r))
    (elementary : ∃ x : LayerSymbol.Poly.W (Fin (quad d)),
      OrderedWordEndpoint.readW r x=readUnit (packedAuto (pair b.L b.R.inv)) r)
    (left : ∀ i,Cong (2*a+Fin.addCases w w i) (b.L.f (gen i)) (gen i))
    (right : ∀ i,Cong (2*a+Fin.addCases w w i) (b.R.f (gen i)) (gen i))
    (rp : 0<r.val) (rl : r.val≤1) (rc : r.val^a≤c) (tiny : c+c≤1) :
    let U := appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.L b.R.inv)) r)))
    let V := appendUnit (appendUnit (appendUnit (readUnit (packedAuto (pair b.R b.R.inv)) r)))
    compose (threePad (K:=K) B) V.f=compose U.f (threePad A) ∧
    WDeep (threeWeights w) (a+a) U ∧ WDeep (threeWeights w) (a+a) V ∧
    PolyUnit U ∧ PolyUnit V ∧
    Generated a (threeWeights w) U ∧ Generated a (threeWeights w) V := by
  intro U V
  have bal:=StableWeightedNormal.balanced_stable_generated b (Fin.addCases w w) tr order arch ha al reg split
    zero elementary left right rp rl rc tiny
  obtain ⟨_,eq,gU,gV⟩:=bal
  rw [packed_three P A pe,packed_three Q B qe] at eq
  have cols (T : Auto (Stream.M (d+d))) (p : ∀ i,Cong (2*a+Fin.addCases w w i) (T.f (gen i)) (gen i)) :
    ColumnDelay (PresentationModel.basis (Z (d+d))) (fun j=>2*a+Fin.addCases w w j) (pair T b.R.inv) := by
    constructor
    · intro i
      change Cong (V:=square (Stream.M (d+d))) (2*a+Fin.addCases w w i) (T.f (gen i),b.R.g 0) (gen i,0)
      rw [b.R.g.zero]
      exact cong_pair (p i) (Cong.refl _ 0)
    · intro i
      change Cong (V:=square (Stream.M (d+d))) (2*a+Fin.addCases w w i) (T.f 0,b.R.g (gen i)) (0,gen i)
      rw [T.f.zero]
      exact cong_pair (Cong.refl _ 0) (invAt (right i))
  refine ⟨eq.symm,packed_unit_deep _ _ ha (cols b.L left),packed_unit_deep _ _ ha (cols b.R right),
    packed_unit_poly _,packed_unit_poly _,gU,gV⟩

#print axioms exact_units
end SFTDimension.ExactBalancedCompiler

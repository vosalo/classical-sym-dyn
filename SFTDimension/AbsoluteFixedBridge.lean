import SFTDimension.AbsoluteFixedDescent
import SFTDimension.AbsoluteStableBridge
import SFTDimension.AbsoluteShorteningMonotone

/-! Iterated rank descent for normalized polynomial defects. The only
remaining algebraic hypothesis is a single fixed-arity row shortening
assertion, used at every larger rank. -/
namespace SFTDimension.AbsoluteFixedBridge
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent
open SeriesInverse SeriesDeterminant Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix WeightedComparisonUnits
open StableWeightedNormal AbsoluteLinearization AbsoluteStableWords AbsoluteDescentAlgebra
open AbsoluteRowStability AbsoluteReductionChoices AbsoluteShorteningMonotone
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

theorem pad_zero {d : Nat} (A : PM d) : AbsoluteLinearization.pad 0 A=A := by
  funext i j n
  rw [pad_code,dif_pos (show i.val<d from i.isLt),dif_pos (show j.val<d from j.isLt)]
  rfl

theorem descend_stable {k d : Nat} (h : Shortening k) (hd : k+1≤d) {A : PM d}
    (p : Polynomial A) (s : Nat) (e : Elem (AbsoluteLinearization.pad s A)) : Elem A := by
  induction s with
  | zero=> rwa [pad_zero] at e
  | succ s ih =>
    have e' : Elem (AbsoluteLinearization.pad 1 (AbsoluteLinearization.pad s A)) := by
      have E := e.recast (Nat.add_assoc d s 1).symm
      have eq := pad_assoc (b:=s) (c:=1) A
      rwa [←eq] at E
    have r : RowShortening (d+s) := rowShortening_of_shortening h (by omega)
    have b : BlockShortening (d+s) := blockShortening_of_shortening h (by omega)
    let i : Fin (d+s) := ⟨0,by omega⟩
    exact ih (descend_one i r b (FiniteRect.square.mpr (pad_poly s p)) e')

theorem normalized_fixed_elem {k d : Nat} (h : Shortening k) (hd : k+1≤d) {A : PM d}
    (p : Polynomial A) (deep : DeepMatrix 1 A) (detA : det A=SeriesInverse.unit Int) : Elem A := by
  obtain ⟨s,e⟩ := normalized_stable_elem p deep detA
  exact descend_stable h hd p s e

/-- The required absolute input restricted to the constant-term-one endpoint. -/
def NormalizedAtRank (d : Nat) : Prop :=
  ∀ A : PM d,Polynomial A → DeepMatrix 1 A → det A=SeriesInverse.unit Int →
    ∃ x : W (Fin d),∀ i j n,x.act (LayerSymbol.Poly.unit j) i n=A i j n

theorem normalized_atRank {k d : Nat} (h : Shortening k) (hd : k+1≤d) :
    NormalizedAtRank d := by
  intro A p deep dt
  obtain ⟨w,e⟩ := (normalized_fixed_elem h hd p deep dt).word
  refine ⟨w,fun i j n=>?_⟩
  rw [←word_coeff,e]

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {r : {x : K // 0≤x}}

theorem read_fixed_word (absolute : NormalizedAtRank d) (A : Auto (Stream.M d))
    (h : Whitehead.Delayed 1 A.f) :
    ∃ x : W (Fin d),OrderedWordEndpoint.readW r x=readUnit A r := by
  obtain ⟨x,e⟩ := absolute _ (read_poly A.f) (AbsoluteStableBridge.read_deep A h)
    (AbsolutePolynomialBridge.read_det_int A h)
  refine ⟨x,?_⟩
  apply AnalyticMatrix.Unit.ext
  funext i j n
  rw [WeightedNormalCertificate.readW_coeff,e]
  rfl

theorem balanced_fixed_word {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} {l : Nat}
    (b : Comparison P Q φ l) (hl : 1≤l)
    (absolute : NormalizedAtRank (d+d)) :
    ∃ x : LayerSymbol.Poly.W (Fin (d+d)),OrderedWordEndpoint.readW r x =
      readUnit (packedAuto (pair b.L b.R.inv)) r := by
  apply read_fixed_word absolute
  apply packed_late
  intro z
  exact WeightedCrossLift.weakenCong hl (cong_pair (b.lateL z.1) (invDelay b.lateR z.2))

#print axioms descend_stable
#print axioms normalized_atRank
#print axioms balanced_fixed_word
end SFTDimension.AbsoluteFixedBridge

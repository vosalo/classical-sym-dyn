import SFTDimension.PackedHighComparison

/-! Stable acceptedness of a comparison is independent of the exact
lift, even when the high weighted lift is constructed later. Fixed
rank ordinary words and the full order premise are explicit. -/
namespace SFTDimension.StableComparisonInvariant
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open SeriesInverse SeriesDeterminant
open Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix
open StableWeightedNormal
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n h : Nat} {r : {x : K // 0≤x}}

theorem fixed_rel (tr : Triple (Fin d)) (order : StableFullOrder tr n)
    {x : LayerSymbol.Poly.W (Fin d)} (p : Stable n (OrderedWordEndpoint.readW r x)) :
    Rel n false x 1 := by
  obtain ⟨s,e⟩:=(stable_iff_word rfl).mp p
  apply pad_descend tr order s
  rw [padW_one]
  exact e

theorem stable_product (tr : Triple (Fin d)) (order : StableFullOrder tr n)
    {x y : LayerSymbol.Poly.W (Fin d)}
    (p : Stable n (OrderedWordEndpoint.readW r x)) (q : Stable n (OrderedWordEndpoint.readW r y)) :
    Stable n (OrderedWordEndpoint.readW r (x*y)) := by
  have t := Rel.mul (fixed_rel tr order p) (fixed_rel tr order q)
  have e : Rel n false (x*y) 1 := t.join (.exactEq (fun _=>rfl))
  exact ⟨0,x*y,e,rfl⟩

theorem read_comp (U V : Auto (Stream.M d)) :
    readUnit (U.comp V) r=readUnit U r*readUnit V r := by
  apply AnalyticMatrix.Unit.ext
  exact readK_comp U.f V.f

theorem read_inverse (U : Auto (Stream.M d)) :
    readUnit U.inv r=(readUnit U r)⁻¹ := by
  apply AnalyticMatrix.Unit.ext
  rfl

theorem pack_inverse {d e : Nat} (U : Auto (direct (Stream.M d) (Stream.M e))) :
    packedAuto U.inv=(packedAuto U).inv := by
  apply auto_ext
  intro z
  rfl
theorem transfer (tr : Triple (Fin d)) (order : StableFullOrder tr n)
    (U V : Auto (Stream.M d)) (x y : LayerSymbol.Poly.W (Fin d))
    (ex : OrderedWordEndpoint.readW r x=readUnit U r)
    (ey : OrderedWordEndpoint.readW r y=readUnit V r)
    (p : Stable n (readUnit U r))
    (q : Stable n (readUnit (V.comp U.inv) r)) : Stable n (readUnit V r) := by
  have rel : OrderedWordEndpoint.readW r (y*x⁻¹)=readUnit (V.comp U.inv) r := by
    change OrderedWordEndpoint.readW r y*OrderedWordEndpoint.readW r x⁻¹=_
    rw [AnalyticStreamBridge.readW_reverse,ex,ey,read_comp,read_inverse]
  rw [←rel] at q
  rw [←ex] at p
  have z:=stable_product tr order q p
  have ef : OrderedWordEndpoint.readW r ((y*x⁻¹)*x)=readUnit V r := by
    change (OrderedWordEndpoint.readW r y*OrderedWordEndpoint.readW r x⁻¹)*OrderedWordEndpoint.readW r x=_
    rw [AnalyticStreamBridge.readW_reverse,ex,ey]
    apply AnalyticMatrix.Unit.ext
    change compose (compose (readUnit V r).f (readUnit U r).g) (readUnit U r).f=(readUnit V r).f
    rw [mul_assocM,(readUnit U r).left,AnalyticMatrix.right_id]
  rwa [ef] at z

theorem independent {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} (hp : 0<h)
    (a b : Comparison P Q φ h) (tr : Triple (Fin (d+d)))
    (order : StableFullOrder tr (h-1))
    (xa xb : LayerSymbol.Poly.W (Fin (d+d)))
    (ea : OrderedWordEndpoint.readW r xa=readUnit (packedAuto a.defect) r)
    (eb : OrderedWordEndpoint.readW r xb=readUnit (packedAuto b.defect) r) :
    Stable (h-1) (readUnit (packedAuto a.defect) r) →
    Stable (h-1) (readUnit (packedAuto b.defect) r) := by
  intro p
  have reg : Regular (Stream.M d) := regularBasis (PresentationModel.basis (Z d))
  have split : Split Stream.T (Stream.M d) := split_identity (PresentationModel.basis (Z d)) (PresentationModel.basis (Z 1))
  have norm := packed_normal (Comparison.independent reg split b a)
  rw [packed_mul,pack_inverse] at norm
  have n' : Normal Stream.T ((h-1)+1) ((packedAuto b.defect).comp (packedAuto a.defect).inv) := by
    rwa [show (h-1)+1=h from by omega]
  exact transfer tr order _ _ xa xb ea eb p (normal_stable n')

#print axioms independent
end SFTDimension.StableComparisonInvariant

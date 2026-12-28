import SFTDimension.StableComparisonInvariant
import SFTDimension.RotorBoardPhysical
import SFTDimension.RelativeMatrixDecision

/-! Stable word normality is closed under products by taking a common
padding height. This does not require fixed-rank absolute elementarity.
Physical rotor calibration supplies the cyclic order needed separately
for the finite relative readout. -/
namespace SFTDimension.StableComparisonClosure
open Lean.Grind Semiring Std AnalyticMatrix AnalyticStableTrack
open LayerSymbol LayerSymbol.Poly RelativeRankDescent RelativeFiniteDecision
open SeriesInverse SeriesDeterminant Whitehead PresentationModel Precision Stream Interpolate
open CrossPresentationDefect StreamBalancedEndpoint FreePolynomialMatrix
open StableWeightedNormal StableComparisonInvariant PerronAppendWord
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n h : Nat} {r : {x : K // 0≤x}}

theorem At.extend {U : AnalyticMatrix.Unit K d r} {s t : Nat} (le : s≤t)
    (p : At n U s) : At n U t := by
  induction t with
  | zero=>
    have e:s=0:=by omega
    subst s
    exact p
  | succ t ih=>
    by_cases q:s=t+1
    · subst s; exact p
    · obtain ⟨w,hw,ew⟩:=ih (by omega)
      exact ⟨appendW w,appendW_rel hw,by rw [padUnit,appendW_read,ew]⟩

theorem padUnit_mul (U V : AnalyticMatrix.Unit K d r) (s : Nat) :
    padUnit (U*V) s = padUnit U s * padUnit V s := by
  induction s with
  | zero=>rfl
  | succ s ih=>simp only [padUnit,ih,appendUnit_mul]

theorem stable_mul {U V : AnalyticMatrix.Unit K d r} (p : Stable n U) (q : Stable n V) :
    Stable n (U*V) := by
  obtain ⟨s,hs⟩:=p
  obtain ⟨t,ht⟩:=q
  let m:=max s t
  obtain ⟨u,hu,eu⟩:=At.extend (t:=m) (by dsimp [m];omega) hs
  obtain ⟨v,hv,ev⟩:=At.extend (t:=m) (by dsimp [m];omega) ht
  refine ⟨m,u*v,(hu.mul hv).join (.exactEq fun _=>rfl),?_⟩
  change OrderedWordEndpoint.readW r u * OrderedWordEndpoint.readW r v = _
  rw [eu,ev,padUnit_mul]

theorem stable_transfer (U V : Auto (Stream.M d))
    (p : Stable n (readUnit U r))
    (q : Stable n (readUnit (V.comp U.inv) r)) : Stable n (readUnit V r) := by
  have e:=stable_mul q p
  rw [←StableComparisonInvariant.read_comp] at e
  have eq : (V.comp U.inv).comp U = V := by
    apply auto_ext
    intro x
    change V.f (U.g (U.f x))=V.f x
    rw [U.left]
  rwa [eq] at e

/-- Stable compatibility is independent of every high comparison
of the very same quotient map, WITHOUT ordinary fixed-rank words
or cyclic full-order hypotheses. -/
theorem independent {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} (hp : 0<h)
    (a b : Comparison P Q φ h) :
    Stable (h-1) (readUnit (packedAuto a.defect) r) →
    Stable (h-1) (readUnit (packedAuto b.defect) r) := by
  intro p
  have reg : Regular (Stream.M d) := regularBasis (PresentationModel.basis (Z d))
  have split : Split Stream.T (Stream.M d) := split_identity (PresentationModel.basis (Z d)) (PresentationModel.basis (Z 1))
  have norm := packed_normal (Comparison.independent reg split b a)
  rw [packed_mul,pack_inverse] at norm
  have n' : Normal Stream.T ((h-1)+1) ((packedAuto b.defect).comp (packedAuto a.defect).inv) := by
    rwa [show (h-1)+1=h from by omega]
  exact stable_transfer _ _ p (normal_stable n')

theorem independent_iff {W X : Space} {P : Presentation (Stream.M d) W}
    {Q : Presentation (Stream.M d) X} {φ : Hom W X} (hp : 0<h)
    (a b : Comparison P Q φ h) :
    Stable (h-1) (readUnit (packedAuto a.defect) r) ↔
    Stable (h-1) (readUnit (packedAuto b.defect) r) :=
  ⟨independent hp a b,independent hp b a⟩

theorem decideNormal_iff (T : Triple (Fin d)) (n : Nat) (x : W (Fin d)) :
    RelativeFiniteDecision.decideNormal T n x=true ↔ Rel n false x 1 :=
  RelativeFiniteDecision.decideNormal_iff T n x (RotorBoardPhysical.stableFullOrder T 0)

theorem decideStable_iff (T : Triple (Fin d)) (n : Nat) (x : W (Fin d)) :
    RelativeFiniteDecision.decideNormal T n x=true ↔ Stable n (OrderedWordEndpoint.readW r x) :=
  stable_decideNormal_iff T (RotorBoardPhysical.stableFullOrder T) x

theorem matrix_run_iff (T : Triple (Fin d)) (n : Nat) (P : RelativeMatrixDecision.Packet d)
    {U : AnalyticMatrix.Unit K d r} (m : RelativeMatrixDecision.Matches P U)
    (e : ∃ x,RelativeMatrixDecision.check P x=true) :
    RelativeMatrixDecision.run T n P e=true ↔ Stable n U :=
  RelativeMatrixDecision.run_iff_stable T n P m e (RotorBoardPhysical.stableFullOrder T)

#print axioms independent_iff
#print axioms decideNormal_iff
#print axioms matrix_run_iff
end SFTDimension.StableComparisonClosure

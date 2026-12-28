import SFTDimension.SeedScaledPerronPaths
import SFTDimension.IntegratedWeightedTrace

/-! Composition of the discounted continuous comparison and exact
weighted endpoint generation, giving one finite monomial trace. -/
namespace SFTDimension.DiscountedPerronTrace
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open SeedScaledPerron AnalyticJointError HubChart AsymmetricGridRounding
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening JointTracking
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open WeightedRoundedScale SeedScaledPerron WeightedPerronPaths AnalyticStableTrack WeightedStableMesh
open PerronAppend PolynomialEval StableFactorInverse PerronHomotopy SeriesAdjugate PerronLift
open RankFreeWeightedRounding WeightedPathSampling
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d h a : Nat} {ρ : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}

theorem append_generated {U : AnalyticMatrix.Unit K d r}
    (hu : Generated a w U) :
    Generated a (appendWeights w 0) (appendUnit U) := by
  induction hu with
  | one => rw [appendUnit_one]; exact .one
  | atom h => exact .atom (append_atom h)
  | mul u v iu iv => rw [appendUnit_mul]; exact .mul iu iv

structure PairData (r : {x : K // 0≤x}) (o : Fin (d+1)) (w : Fin (d+1)→Nat) (F X : M K (d+1))
    (f : Nat→K) (ρ B M a e : K) (l : Nat) where
  Z : Fin (d+1)→Fin (d+1)→K
  W : Fin (d+1)→Fin (d+1)→K
  AF : Fin (d+1)→Fin (d+1)→K
  AX : Fin (d+1)→Fin (d+1)→K
  pf : Polynomial F
  px : Polynomial X
  df : DeepMatrix 1 F
  dx : DeepMatrix 1 X
  dt : det F=normalized ρ f
  tx : det X=normalized ρ f
  fv : MatrixEval ρ F Z
  xv : MatrixEval ρ X W
  af : MatrixEval ρ (adjugate F) AF
  ax : MatrixEval ρ (adjugate X) AX
  aden : a≤magnitude (AF o o)
  xden : a≤magnitude (AX o o)
  fa : WA w F
  xa : WA w X
  Fb : NormBound r.val B F
  Xb : NormBound r.val B X
  afb : NormBound r.val M (adjugate F)
  axb : NormBound r.val M (adjugate X)
  gfb : NormBound r.val M (adjugate (replaceRow F o (basis o)))
  gxb : NormBound r.val M (adjugate (replaceRow X o (basis o)))
  Fwb : RightWeightBound r.val B (fun j=>r.val^w j) F
  Xwb : RightWeightBound r.val B (fun j=>r.val^w j) X
  gXwb : RightWeightBound r.val M (fun j=>r.val^w j) (adjugate (replaceRow X o (basis o)))
  late : WM (fun _=>0) w l (sub X F)
  eb : NormBound r.val e (sub X F)
  ec : Discount r.val e w (sub X F)

/-- Rank-free analytic trace synthesis with exactly three additional
weight-zero slots beyond the supplied weighted endpoint certificate. -/
theorem finite_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val≤1)
    {f : Nat→K} (factor : StableFactorization r.val f)
    {B M a : K} (B1 : 1≤B) (Mp : 0≤M) (ap : 0<a) :
    ∃ C c : K, 0≤C ∧ 1≤c ∧ B≤c ∧
    ∀ (d h b₁ b₂ : Nat) (o : Fin (d+1)) (w : Fin (d+1)→Nat)
      (F X : AnalyticMatrix.M K (d+1)) (e T δ β₁ β₂ ε₁ ε₂ η : K),
      0≤e → e≤1 → 0<h → h≤b₂+b₂ →
      ∀ (P : Params (appendWeights w 0) r T ε₁ δ β₁ η (h+h) b₁ 6 1 1)
        (Q : Params (appendWeights w 0) r T ε₂ δ β₂ η (h+h) b₂ 6 1 1)
        (out : Data (r:=r) (stableWeights (appendWeights w 0)) T δ),
      b₁+b₁≤b₂ → β₂+β₂≤coefficient T ε₁ 1 → coefficient T ε₂ 1≤coefficient T δ 1 →
      ∀ (p : PairData r o w F X f ρ B M a e (b₂+b₂))
        (U V : Unit K (d+1) r) (Z : Fin (d+1)→Fin (d+1)→K),
      WDeep w (b₂+b₂) U → WDeep w (b₂+b₂) V →
      PolyUnit U → PolyUnit V →
      Generated b₂ w U → Generated b₂ w V →
      compose F V.f=compose U.f X → MatrixEval ρ U.f Z →
      (∀ v, v o=1 → PerronDivision.rowMul v p.Z=(fun _=>0) → 0<PerronDivision.rowMul v Z o) →
      let X' := stableMatrix (appendSlot X)
      let F' := stableMatrix (appendSlot F)
      let W' := stableWeights (appendWeights w 0)
      let γ := coefficient T δ 25
      let E := C*e+(γ+γ+T*γ*γ)*(c+C*e*T)
      ScaledAnalyticTrace X' F' W' h E (stable (appendUnit U)) (stable (appendUnit V)) ∧
      presentation X' (stable (appendUnit U)) (stable (appendUnit V))=F' := by
  have Bp : 0≤B := by grind
  obtain ⟨C,c0,Cp,c01,paths⟩ := comparison_discounted_paths arch hp hr rl factor Bp Mp ap
  let c := c0+B
  have c1 : 1≤c := by unfold c; grind
  have bc : B≤c := by unfold c; grind
  refine ⟨C,c,Cp,c1,bc,?_⟩
  intro d h b₁ b₂ o w F X e T δ β₁ β₂ ε₁ ε₂ η ep e1 hh hb P Q out dep short inc p U V Z Ud Vd Up Vp Ug Vg comp ev pos
  have lpos : 0<b₂+b₂ := by omega
  obtain ⟨L,R,lu,ru,l0,r0,l1,r1,H⟩ := paths d (b₂+b₂) o w 0 F X p.Z p.W p.AF p.AX
    lpos p.pf p.px p.df p.dx p.dt p.tx p.fv p.xv p.af p.ax p.aden p.xden p.fa p.xa p.Fb p.Xb
    p.afb p.axb p.gfb p.gxb p.Fwb p.Xwb p.gXwb e ep e1 p.late p.eb p.ec U V Z Ud Vd Up.1 Up.2.1 Vp.1 comp ev pos
  have lt : WM (fun _=>0) (appendWeights w 0) h (sub (appendSlot X) (appendSlot F)) :=
    (append_weighted_difference p.late).weaken hb
  have lg : WGrid (appendWeights w 0) (b₂+b₂) (L 1) := by
    refine ⟨(H 1 ⟨OrderedRing.zero_le_one,by grind⟩).1,?_⟩
    rw [l1]
    exact (append_polyUnit Up).2.2.1
  have rg : WGrid (appendWeights w 0) (b₂+b₂) (R 1) := by
    refine ⟨(H 1 ⟨OrderedRing.zero_le_one,by grind⟩).2.1,?_⟩
    rw [r1]
    exact (append_polyUnit Vp).2.2.1
  have lgen : Generated b₂ (appendWeights w 0) (L 1) := by rw [l1]; exact append_generated Ug
  have rgen : Generated b₂ (appendWeights w 0) (R 1) := by rw [r1]; exact append_generated Vg
  have ref : RightWeightBound r.val c (fun j=>r.val^(appendWeights w 0 j)) (appendSlot F) := by
    exact (append_right_weighted B1 p.Fwb).mono_generic (fun _=>power_nonneg r.property _) bc
  have trace := trace_of_paths Fl arch P Q out dep short inc _ _ lt (append_filtered w 0 p.fa)
    c1 (OrderedRing.mul_nonneg Cp ep) ref L R lu ru l0 r0
    (fun s hs=>(H s hs).1) (fun s hs=>(H s hs).2.1) lg rg lgen rgen
    (fun s hs=>norm_mono (H s hs).2.2.1 (by unfold c;grind)) (fun s hs=>(H s hs).2.2.2.2)
  rw [l1,r1] at trace
  refine ⟨trace,?_⟩
  rw [stable_presentation,append_pres]
  have target : presentation X U V=F := by
    unfold presentation
    rw [←mul_assocM,←comp,mul_assocM,V.right,right_id]
  rw [target]

#print axioms append_generated
#print axioms finite_trace
end SFTDimension.DiscountedPerronTrace

import SFTDimension.WeightedPathSampling
import SFTDimension.SeedScaledReferenceInverse

/-! The continuous comparison and exact mesh now meet as a single
weighted integral trace theorem. Inverse path sampling is explicit. -/
namespace SFTDimension.WeightedPathSampling
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open WeightedRoundedScale SeedScaledPerron WeightedPerronPaths AnalyticStableTrack WeightedStableMesh
open LayerSymbol LayerSymbol.Laws LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open PerronPathLift RankFreeWeightedRounding AsymmetricGridRounding
open OrderedScale (time)
open PerronAppend AnalyticJointError HubChart Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d h : Nat} {T δ : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}

theorem append_right_weighted {F : M K d} {b : K} (b1 : 1≤b)
    (norm : RightWeightBound r.val b (fun j=>r.val^w j) F) :
    RightWeightBound r.val b (fun j=>r.val^(appendWeights w 0 j)) (appendSlot F) := by
  intro n j
  cases j using Fin.lastCases
  · rw [sum]
    rw [sum_zero _ (fun k=>by rw [appendSlot_cl,SeriesDeterminant.mass_zero];grind)]
    simp only [appendSlot_ll,appendWeights,Fin.lastCases_last,pow_zero,Semiring.one_mul,AddCommMonoid.zero_add,Semiring.mul_one]
    exact IsPreorder.le_trans _ _ _ (AnalyticMatrix.mass_unit r.val n) b1
  · rw [sum]
    simp only [appendSlot_cc,appendSlot_lc,appendWeights,Fin.lastCases_castSucc,Fin.lastCases_last,
      pow_zero,SeriesDeterminant.mass_zero,mul_zero,add_zero]
    exact norm n _

def stableMatrix (F : M K d) := appendSlot (appendSlot F)

theorem stable_presentation (F : M K d) (x y : AnalyticMatrix.Unit K d r) :
    presentation (stableMatrix F) (stable x) (stable y)=stableMatrix (presentation F x y) := by
  unfold stableMatrix stable
  rw [append_pres,append_pres]

/-- Given actual continuous multiplier paths with the precise weighted
endpoint certificates, obtain a finite integral trace of the original
two presentations after exactly two more zero slots. The only required
path error estimate is relative to the fixed target; a uniform
right-weight estimate follows from its summable discount. -/
theorem trace_of_paths (Fl : IntegralRounding.Floor K) (arch : Arch K)
    {b₁ b₂ : Nat} {β₁ β₂ ε₁ ε₂ η : K} {w : Fin (d+1)→Nat}
    (P : Params w r T ε₁ δ β₁ η (h+h) b₁ 6 1 1)
    (Q : Params w r T ε₂ δ β₂ η (h+h) b₂ 6 1 1)
    (out : Data (r:=r) (stableWeights w) T δ)
    (depth : b₁+b₁≤b₂) (short : β₂+β₂≤coefficient T ε₁ 1)
    (inc : coefficient T ε₂ 1≤coefficient T δ 1)
    (F G : M K (d+1)) (late : WM (fun _=>0) w h (sub F G)) (wa : WA w G)
    {c e : K} (c1 : 1≤c) (ep : 0≤e)
    (ref : RightWeightBound r.val c (fun j=>r.val^w j) G)
    (L R : K→AnalyticMatrix.Unit K (d+1) r)
    (lu : UniformAbs L) (ru : UniformAbs R) (l0 : L 0=1) (r0 : R 0=1)
    (ld : ∀ s,OnInterval s→WDeep w (b₂+b₂) (L s))
    (rd : ∀ s,OnInterval s→WDeep w (b₂+b₂) (R s))
    (lg : WGrid w (b₂+b₂) (L 1)) (rg : WGrid w (b₂+b₂) (R 1))
    (le : Generated b₂ w (L 1)) (re : Generated b₂ w (R 1))
    (sz : ∀ s,OnInterval s→NormBound r.val c (presentation F (L s) (R s)))
    (close : ∀ s,OnInterval s→Discount r.val e w (sub (presentation F (L s) (R s)) G)) :
    let γ := coefficient T δ 25
    let B := c+e*T
    ScaledAnalyticTrace (stableMatrix F) (stableMatrix G) (stableWeights w) h
      (e+(γ+γ+T*γ*γ)*B) (stable (L 1)) (stable (R 1)) := by
  have pos : 0<b₂+b₂ := by have := Q.positive; omega
  let L' := fun s=>(L s)⁻¹
  let R' := fun s=>(R s)⁻¹
  have zl : L' 0=1 := by unfold L'; rw [l0,←inv_unique (one_mul (1:AnalyticMatrix.Unit K (d+1) r))]
  have zr : R' 0=1 := by unfold R'; rw [r0,←inv_unique (one_mul (1:AnalyticMatrix.Unit K (d+1) r))]
  obtain ⟨m,mp,X,Y,xt,yt⟩ := common_tracks Fl arch P Q out depth short inc L' R' lu.inverse ru.inverse zl zr
    (fun s hs=>(ld s hs).inv pos) (fun s hs=>(rd s hs).inv pos) (lg.inv pos) (rg.inv pos) le.inv re.inv
  have ll : (stable (L' 1))⁻¹=stable (L 1) := by unfold L'; rw [stable_inv,inv_inv]
  have rr : (stable (R' 1))⁻¹=stable (R 1) := by unfold R'; rw [stable_inv,inv_inv]
  rw [ll] at xt; rw [rr] at yt
  let B := c+e*T
  have B1 : 1≤B := by
    unfold B; have := OrderedRing.mul_nonneg ep (show 0≤T by have := out.tp;grind); grind
  have bp : 0≤B := by grind
  have ss (i : Nat) :
      presentation (stableMatrix F) ((stable ∘ sample L' m) i)⁻¹ ((stable ∘ sample R' m) i)⁻¹ =
        stableMatrix (presentation F (L (time K m i)) (R (time K m i))) := by
    change presentation (stableMatrix F) (stable ((L (time K m i))⁻¹))⁻¹
      (stable ((R (time K m i))⁻¹))⁻¹=_
    rw [stable_inv,stable_inv,inv_inv,inv_inv,stable_presentation]
  have hL0 : (stable ∘ sample L' m) 0=1 := by change stable (sample L' m 0)=1; rw [sample_zero,zl,stable_one]
  have hR0 : (stable ∘ sample R' m) 0=1 := by change stable (sample R' m 0)=1; rw [sample_zero,zr,stable_one]
  have ws : WA (stableWeights w) (stableMatrix G) := append_filtered _ _ (append_filtered _ _ wa)
  have ls : WM (fun _=>0) (stableWeights w) h (sub (stableMatrix F) (stableMatrix G)) :=
    append_weighted_difference (append_weighted_difference late)
  have z := WeightedPairedTrace.track_trace out bp ws ls xt yt hL0 hR0
    (fun i _=>by rw [ss]; exact appendSlot_norm B1 (appendSlot_norm B1
      (norm_mono (sz _ ⟨OrderedScale.time_nonneg _ _,OrderedScale.time_le _ _⟩) (by unfold B; have := OrderedRing.mul_nonneg ep (show 0≤T by have := out.tp;grind); grind))))
    (fun i _=>by rw [ss]; exact append_right_weighted B1 (append_right_weighted B1
      (weighted_of_near ep ref (close _ ⟨OrderedScale.time_nonneg _ _,OrderedScale.time_le _ _⟩) P.output.st)))
    (fun i _=>by rw [ss]; exact append_discount ep 0 (append_discount ep 0
      (close _ ⟨OrderedScale.time_nonneg _ _,OrderedScale.time_le _ _⟩)))
  exact z

#print axioms trace_of_paths
end SFTDimension.WeightedPathSampling

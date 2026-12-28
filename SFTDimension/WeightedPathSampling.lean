import SFTDimension.WeightedPairedTrace
import SFTDimension.AnalyticPathSampling

/-! Synchronize actual continuous paths in the weighted small control.
The number of sample times may depend on the weights; every tolerance,
atom delay and spare bound is independent of that number. -/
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
 {d a h : Nat} {T δ : K} {r : {x : K // 0≤x}} {w : Fin d→Nat}

theorem relative_weighted (P : Data (r:=r) w T δ) (arch : Arch K)
    {L : K→AnalyticMatrix.Unit K d r} (H : UniformAbs L) :
    ∃ η,0<η ∧ ∀ s t, OnInterval s → OnInterval t → magnitude (t-s)≤η →
      (scaledControl P).ball 1 ((L s)⁻¹*(L t)) := by
  obtain ⟨Q,hQ⟩ := P.wmax
  let γ := coefficient T δ 1
  have gp : 0<γ := by
    unfold γ
    rw [coefficient_one]
    exact OrderedRing.mul_pos (inv_pos_iff.mpr P.tp) P.dp
  let ε := γ*r.val^Q
  have ep : 0<ε := OrderedRing.mul_pos gp (AnalyticSpareBounds.pos_pow P.rp Q)
  obtain ⟨η,ηp,R⟩ := H.relative arch ε ep
  refine ⟨η,ηp,?_⟩
  intro s t hs ht st
  have p := R s t hs ht st
  have rad : AnalyticMatrix.rad ε 1=ε := by
    unfold AnalyticMatrix.rad; rw [pow_succ,pow_zero,Semiring.one_mul]; grind
  unfold SymBall at p
  rw [rad] at p
  exact ⟨norm_discount (by grind) (by have := P.rl; grind) Q hQ p.1,
    norm_discount (by grind) (by have := P.rl; grind) Q hQ p.2⟩

def sample (L : K→AnalyticMatrix.Unit K d r) (m i : Nat) :=
  L (time K m i)

theorem sample_zero (L : K→AnalyticMatrix.Unit K d r) (m : Nat) :
    sample L m 0=L 0 := by
  unfold sample
  have z : time K m 0=0 := by
    unfold time; simp [Field.div_eq_mul_inv,natCast_zero,zero_mul]
  rw [z]

theorem sample_last (L : K→AnalyticMatrix.Unit K d r) {m : Nat} (hm : 0<m) :
    sample L m m=L 1 := by
  unfold sample
  have t : time K m m=1 := by
    unfold time
    rw [Nat.min_self,Nat.max_eq_right (by omega : 1≤m),
      Field.div_eq_mul_inv,Field.mul_inv_cancel (by
        have := OrderedRing.pos_natCast_of_pos (R:=K) m hm
        grind)]
  rw [t]

theorem sample_slow (P : Data (r:=r) w T δ) (arch : Arch K)
    (L : K→AnalyticMatrix.Unit K d r) (un : UniformAbs L) :
    Late (fun m=>∀ i,i<m→Near (scaledControl P) 2 (sample L m i) (sample L m (i+1))) := by
  obtain ⟨η,hη,close⟩ := relative_weighted P arch un
  obtain ⟨k,hk⟩ := arch.unbounded η hη 1
  refine ⟨k,fun m hm i hi => ?_⟩
  apply (scaledControl P).mono (by omega : 1≤2)
  apply close _ _ ⟨OrderedScale.time_nonneg _ _, OrderedScale.time_le _ _⟩
      ⟨OrderedScale.time_nonneg _ _, OrderedScale.time_le _ _⟩
  rw [OrderedScale.time_step hi]
  have hp := OrderedRing.pos_natCast_of_pos (R:=K) m (by omega)
  apply Classical.byContradiction
  intro neg
  have ht := OrderedRing.mul_lt_mul_of_pos_right (show η < (1:K)/(m:K) by grind) hp
  rw [Field.div_mul_cancel (by grind)] at ht
  have hkm := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ hm
  have E := OrderedRing.mul_le_mul_of_nonneg_right hkm (by grind : 0≤η)
  grind

/-- Only one common partition is needed for two weighted paths. -/
theorem common_samples (P : Data (r:=r) w T δ) (arch : Arch K)
    (L R : K→AnalyticMatrix.Unit K d r) (lu : UniformAbs L) (ru : UniformAbs R) :
    ∃ m : Nat,0<m ∧
      (∀ i,i<m→Near (scaledControl P) 2 (sample L m i) (sample L m (i+1))) ∧
      (∀ i,i<m→Near (scaledControl P) 2 (sample R m i) (sample R m (i+1))) := by
  obtain ⟨m,h⟩ := (sample_slow P arch L lu).both (sample_slow P arch R ru)
  exact ⟨m+1,by omega,h _ (by omega)⟩

theorem append_weighted_difference {F G : M K d}
    (p : WM (fun _=>0) w h (sub F G)) :
    WM (fun _=>0) (appendWeights w 0) h (sub (appendSlot F) (appendSlot G)) := by
  intro i j n hn
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · unfold sub add neg; rw [appendSlot_ll,appendSlot_ll]; grind
  · unfold sub add neg; rw [appendSlot_lc,appendSlot_lc]; grind
  · unfold sub add neg; rw [appendSlot_cl,appendSlot_cl]; grind
  · rename_i i j
    have e := p i j n (by simpa [appendWeights] using hn)
    unfold sub add neg at e ⊢
    rw [appendSlot_cc,appendSlot_cc]
    exact e

/-- A discounted perturbation gives the right-weight operator bound
needed at sampled presentations; no extra continuous path norm is
required. -/
theorem weighted_of_near {F G : M K d} {b e : K} (ep : 0≤e)
    (ref : RightWeightBound r.val b (fun j=>r.val^w j) G)
    (close : Discount r.val e w (sub F G))
    (st : sum d (fun j=>r.val^w j)≤T) :
    RightWeightBound r.val (b+e*T) (fun j=>r.val^w j) F := by
  let E := sub F G
  have wp (j : Fin d) : 0≤r.val^w j := power_nonneg r.property _
  have bound := (close.entryCaps r.property ep).right_bound r.property ep wp
  have B := bound.add r.property wp ref
  have z : add E G=F := by funext i j n; unfold E sub add neg; grind
  rw [z] at B
  intro n j
  apply IsPreorder.le_trans _ _ _ (B n j)
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (wp j)
  have := OrderedRing.mul_le_mul_of_nonneg_left st ep
  grind

/-- Actual continuous inverse-multiplier paths are tracked on the same
two spare positions. The endpoint word is exact, not a limit. -/
theorem common_tracks (Fl : IntegralRounding.Floor K) (arch : Arch K)
    {b₁ b₂ : Nat} {β₁ β₂ ε₁ ε₂ η : K} {w : Fin (d+1)→Nat}
    (P : Params w r T ε₁ δ β₁ η a b₁ 6 1 1)
    (Q : Params w r T ε₂ δ β₂ η a b₂ 6 1 1)
    (out : Data (r:=r) (stableWeights w) T δ)
    (depth : b₁+b₁≤b₂) (short : β₂+β₂≤coefficient T ε₁ 1)
    (inc : coefficient T ε₂ 1≤coefficient T δ 1)
    (L R : K→AnalyticMatrix.Unit K (d+1) r)
    (lu : UniformAbs L) (ru : UniformAbs R) (l0 : L 0=1) (r0 : R 0=1)
    (ld : ∀ s,OnInterval s→WDeep w (b₂+b₂) (L s))
    (rd : ∀ s,OnInterval s→WDeep w (b₂+b₂) (R s))
    (lg : WGrid w (b₂+b₂) (L 1)) (rg : WGrid w (b₂+b₂) (R 1))
    (le : Generated b₂ w (L 1)) (re : Generated b₂ w (R 1)) :
    ∃ m : Nat, 0<m ∧ ∃ X Y,
      Track (scaledControl out) (WeightedAtom a (stableWeights w)) (stable ∘ sample L m) m
        25 8 X (stable (L 1))⁻¹ ∧
      Track (scaledControl out) (WeightedAtom a (stableWeights w)) (stable ∘ sample R m) m
        25 8 Y (stable (R 1))⁻¹ := by
  obtain ⟨m,mp,ln,rn⟩ := common_samples Q.input arch L R lu ru
  have ln0 : sample L m 0=1 := by rw [sample_zero,l0]
  have rn0 : sample R m 0=1 := by rw [sample_zero,r0]
  have llg : WGrid w (b₂+b₂) (sample L m m) := by rw [sample_last L mp]; exact lg
  have rrg : WGrid w (b₂+b₂) (sample R m m) := by rw [sample_last R mp]; exact rg
  have lle : Generated b₂ w (sample L m m) := by rw [sample_last L mp]; exact le
  have rre : Generated b₂ w (sample R m m) := by rw [sample_last R mp]; exact re
  obtain ⟨X,x⟩ := track_generated Fl arch P Q out depth short inc (sample L m) ln0
    (fun i _=>ld _ ⟨OrderedScale.time_nonneg _ _,OrderedScale.time_le _ _⟩) ln llg lle
  obtain ⟨Y,y⟩ := track_generated Fl arch P Q out depth short inc (sample R m) rn0
    (fun i _=>rd _ ⟨OrderedScale.time_nonneg _ _,OrderedScale.time_le _ _⟩) rn rrg rre
  rw [sample_last L mp] at x
  rw [sample_last R mp] at y
  exact ⟨m,mp,X,Y,x,y⟩

#print axioms common_tracks
#print axioms weighted_of_near
end SFTDimension.WeightedPathSampling

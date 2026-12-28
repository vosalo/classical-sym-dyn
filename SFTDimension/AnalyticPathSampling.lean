import SFTDimension.AnalyticStableTrack
import SFTDimension.JointTracking
import SFTDimension.OrderedWordEndpoint

/-! Uniform sampling of genuine analytic paths over an ordered field.
Both multipliers can be tracked at common parameter times; the bound
does not depend on either modulus of continuity. -/
namespace SFTDimension.AnalyticPathSampling
open Lean.Grind Semiring Std AnalyticMatrix AnalyticRoots LoopTracking
open IntegralRounding (magnitude)
open SeriesDeterminant LoopShortening
open OrderedScale (time)
open LayerSymbol.Laws Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d a b : Nat} {r : {x : K // 0≤x}} {δ ε : K}

structure UniformDeepPath (d b : Nat) (r : {x : K // 0≤x}) where
  value : K → Unit K (d+1) r
  start : value 0 = 1
  deep : ∀ s, 0≤s → s≤1 → DeepSL b (value s)
  grid : GridSL b (value 1)
  uniform : ∀ ε : K, 0<ε → ∃ η : K, 0<η ∧
    ∀ s t : K, 0≤s → s≤1 → 0≤t → t≤1 → magnitude (t-s)≤η →
      SymBall ε 1 ((value s)⁻¹*(value t))

def sample {b : Nat} (P : UniformDeepPath d b r) (m i : Nat) : Unit K (d+1) r :=
  P.value (time K m i)

theorem sample_zero {b : Nat} (P : UniformDeepPath d b r) (m : Nat) :
    sample P m 0=1 := by
  unfold sample
  have z : time K m 0=0 := by
    unfold time; simp [Field.div_eq_mul_inv,natCast_zero,zero_mul]
  rw [z,P.start]

theorem sample_last {b : Nat} (P : UniformDeepPath d b r) {m : Nat} (hm : 0<m) :
    sample P m m=P.value 1 := by
  unfold sample
  have t : time K m m=1 := by
    unfold time
    rw [Nat.min_self,Nat.max_eq_right (by omega : 1≤m),
      Field.div_eq_mul_inv,Field.mul_inv_cancel (by
        have := OrderedRing.pos_natCast_of_pos (R:=K) m hm
        grind)]
  rw [t]

theorem sample_deep {b : Nat} (P : UniformDeepPath d b r) (m i : Nat) :
    DeepSL b (sample P m i) := P.deep _ (OrderedScale.time_nonneg m i) (OrderedScale.time_le m i)

theorem sample_slow {b : Nat} (P : UniformDeepPath d b r) (arch : Arch K)
    (ep : 0<ε) :
    Late (fun m => ∀ i, i<m → Near (control ε ep) 2 (sample P m i) (sample P m (i+1))) := by
  obtain ⟨η,hη,close⟩ := P.uniform ε ep
  obtain ⟨k,hk⟩ := arch.unbounded η hη 1
  refine ⟨k,fun m hm i hi => ?_⟩
  apply (control ε ep).mono (by omega : 1≤2)
  apply close _ _ (OrderedScale.time_nonneg _ _) (OrderedScale.time_le _ _)
      (OrderedScale.time_nonneg _ _) (OrderedScale.time_le _ _)
  rw [OrderedScale.time_step hi]
  have hp := OrderedRing.pos_natCast_of_pos (R:=K) m (by omega)
  apply Classical.byContradiction
  intro neg
  have ht := OrderedRing.mul_lt_mul_of_pos_right (show η < (1:K)/(m:K) by grind) hp
  rw [Field.div_mul_cancel (by grind)] at ht
  have hkm := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ hm
  have E := OrderedRing.mul_le_mul_of_nonneg_right hkm (by grind : 0≤η)
  grind

/-- Two paths can use one partition of the same mesh times, irrespective
of their relative modulus of continuity. -/
theorem common_samples {b : Nat} (L R : UniformDeepPath d b r) (arch : Arch K) (ep : 0<ε) :
    ∃ m : Nat, 0<m ∧
      (∀ i, i<m → Near (control ε ep) 2 (sample L m i) (sample L m (i+1))) ∧
      (∀ i, i<m → Near (control ε ep) 2 (sample R m i) (sample R m (i+1))) := by
  obtain ⟨m,h⟩ := (sample_slow L arch ep).both (sample_slow R arch ep)
  exact ⟨m+1,by omega,h _ (by omega)⟩

open AnalyticStableTrack
open LayerSymbol.Poly

/-- Two continuous inverse-multiplier paths with exact high polynomial
endpoint certificates have simultaneous exact left monomial walks.
The only parameter continuity hypothesis is relative uniform continuity
of the given analytic paths, in their original rank. -/
theorem common_exact_tracks {ε ε' δ' : K}
    (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (P : OrderedScale.Params d a r.val ε δ)
    (Q : OrderedScale.Params d b r.val ε' δ')
    (dp : 0<δ) (ab : a+a≤b) (l : δ'≤δ) (short : δ'≤ε) (incl : ε'≤δ)
    (L R : UniformDeepPath d (b+b) r)
    (t : Triple (Fin (d+1)))
    (w z : W (Fin (d+1)))
    (hw : Rel (DelaySort.top b) false w 1) (hz : Rel (DelaySort.top b) false z 1)
    (ew : OrderedWordEndpoint.readW r w = L.value 1)
    (ez : OrderedWordEndpoint.readW r z = R.value 1) :
    ∃ m X Y, 0<m ∧
      Track (control δ dp) (SignedAtom a) (stable ∘ sample L m) m
        (1+max (4*((d+1)*(d+1)+4*(d+1))*1) 2)
        (1+1+((d+1)*(d+1)+4*(d+1))*1) X (stable (L.value 1))⁻¹ ∧
      Track (control δ dp) (SignedAtom a) (stable ∘ sample R m) m
        (1+max (4*((d+1)*(d+1)+4*(d+1))*1) 2)
        (1+1+((d+1)*(d+1)+4*(d+1))*1) Y (stable (R.value 1))⁻¹ := by
  obtain ⟨m,mp,ln,rn⟩ := common_samples L R arch Q.ep
  obtain ⟨wl,el,pl,fl⟩ := OrderedWordEndpoint.shared_endpoint Q (by omega : a≤b) l t hw
  obtain ⟨wr,er,pr,fr⟩ := OrderedWordEndpoint.shared_endpoint Q (by omega : a≤b) l t hz
  have lg : GridSL (b+b) (sample L m m) := by rw [sample_last L mp]; exact L.grid
  have rg : GridSL (b+b) (sample R m m) := by rw [sample_last R mp]; exact R.grid
  have le : LoopShortening.read fullRoot wl=sample L m m := by rw [el,ew,sample_last L mp]
  have re : LoopShortening.read fullRoot wr=sample R m m := by rw [er,ez,sample_last R mp]
  obtain ⟨X,hX⟩ := concrete_track Fl arch P Q dp ab l short incl (sample L m)
    (sample_zero L m) (fun i _ => sample_deep L m i) ln lg wl pl le fl
  obtain ⟨Y,hY⟩ := concrete_track Fl arch P Q dp ab l short incl (sample R m)
    (sample_zero R m) (fun i _ => sample_deep R m i) rn rg wr pr re fr
  rw [sample_last L mp] at hX
  rw [sample_last R mp] at hY
  exact ⟨m,X,Y,mp,hX,hY⟩

end SFTDimension.AnalyticPathSampling

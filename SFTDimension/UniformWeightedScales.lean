import SFTDimension.WeightedScaleFeasibility

/-! Uniform choice of the weighted rounded-scale parameters.  Only the
discounted mass T enters the choices, even if the dimension, weights,
or word lengths increase. -/
namespace SFTDimension.UniformWeightedScales
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare AnalyticRoots
open SeriesInverse SeriesDeterminant AnalyticSpareBounds WeightFilteredAlgebra
open RankFreeDiscountNorm RankFreeEntryDet RankFreeCapNorm WeightedNormalEndpoint
open WeightedSmallControl WeightedLoopCorrection RankFreePrefixCapRoute
open WeightedSeriesWord PrefixBufferedMesh PrefixRoundedMesh
open RankFreeWeightedRounding RankFreeDiscountRounding RankFreeScaledRoute
open WeightedRoundedScale SeedScaledPerron WeightedPerronPaths AnalyticStableTrack
open LayerSymbol LoopTracking LoopShortening
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d a : Nat} {η T δ : K} {r : {x : K // 0≤x}} {w : Fin (d+1)→Nat}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000

/-- Construct the scalar tolerances BEFORE receiving any rank, weights,
or final concrete board. -/
theorem scalar_uniform (arch : Arch K)
    (rp : 0<r.val) (rl : r.val<1) (tp : 1≤T) (dp : 0<δ)
    (et : η≤coefficient T δ 1)
    {lam : K} (lp : 0<lam) (le : lam≤η) (a₀ : Nat) :
    ∃ b ε β, a₀≤b ∧ β+β≤lam ∧ ε≤lam ∧ 0<ε ∧
      ∀ (d : Nat) (w : Fin (d+1)→Nat), Data (r:=r) w T δ → w 0=0 →
        Nonempty (Params w r T ε δ β η a b 6 1 1) := by
  have tpos : 0<T := by grind
  obtain ⟨k,hk⟩ := arch.unbounded (1-r.val) (by have := rl;grind) 1
  let α : K := (k:K)+1
  have ap : 0<α := by unfold α;grind
  have am : 1≤α*(1-r.val) := by unfold α; have := rl;grind
  let E := (4+8*T)*α
  let L := 15*E
  let M := 2*L+1
  let V := 100+4*T
  have ep : 0<E := OrderedRing.mul_pos (by grind) ap
  have lpos : 0<L := OrderedRing.mul_pos (by grind) ep
  have mpos : 0<M := by unfold M;grind
  have vpos : 0<V := by unfold V;grind
  let S := 1+2*M+T*E+4*T*α+12*T*α+4*T*L+2*T*V*M+(4*T+2)*M+8*V*M
  have tα : 0<T*α := OrderedRing.mul_pos tpos ap
  have tE : 0<T*E := OrderedRing.mul_pos tpos ep
  have tL : 0<T*L := OrderedRing.mul_pos tpos lpos
  have tvm : 0<T*V*M := OrderedRing.mul_pos (OrderedRing.mul_pos tpos vpos) mpos
  have vm : 0<V*M := OrderedRing.mul_pos vpos mpos
  have tM : 0<(4*T+2)*M := OrderedRing.mul_pos (by grind) mpos
  have s1 : 1≤S := by unfold S; grind
  have sb : 2*M≤S := by unfold S;grind
  have se : T*E≤S := by unfold S;grind
  have srB : 4*T*α≤S := by unfold S;grind
  have srC : 12*T*α≤S := by unfold S;grind
  have seB : 4*T*L≤S := by unfold S;grind
  have sv : 2*T*V*M≤S := by unfold S;grind
  have svB : (4*T+2)*M≤S := by unfold S;grind
  have spref : 8*V*M≤S := by unfold S;grind
  let ζ := if lam≤1 then lam else (1:K)
  have ζp : 0<ζ := by unfold ζ;split <;> grind
  have ζ1 : ζ≤1 := by unfold ζ;split <;> grind
  have ζlam : ζ≤lam := by unfold ζ;split <;> grind
  obtain ⟨θ,θp,hθ⟩ := arch.small ζ ζp S (by grind)
  obtain ⟨b,hb,hx⟩ := OrderedScale.geometric_small arch rp rl θp (max (max 1 a) a₀)
  let x := r.val^b
  have xp : 0<x := OrderedScale.geometric_positive rp b
  have xn : 0≤x := by grind
  have x1 : x≤1 := power_le_one r.property (by have := rl;grind) b
  have x2p : 0<x*x := OrderedRing.mul_pos xp xp
  have x2 : x*x≤x := by simpa only [mul_one] using OrderedRing.mul_le_mul_of_nonneg_left x1 xn
  have sm : S*x≤ζ := IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left hx (by grind)) hθ
  have tiny {c : K} (h : c≤S) : c*x≤ζ :=
    IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right h xn) sm
  have tiny2 {c : K} (cp : 0≤c) (h : c≤S) : c*(x*x)≤ζ :=
    IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_left x2 cp) (tiny h)
  let β := M*x
  let ε := (T*E)*(x*x)
  let Rγ := α*(x*x)
  let RB := T*Rγ
  let RC := 6*RB
  let G := L*(x*x)
  let B := T*G
  let v := V*β
  have βp : 0<β := OrderedRing.mul_pos mpos xp
  have εp : 0<ε := OrderedRing.mul_pos tE x2p
  have γp : 0<Rγ := OrderedRing.mul_pos ap x2p
  have rbp : 0<RB := OrderedRing.mul_pos tpos γp
  have rcp : 0<RC := OrderedRing.mul_pos (by grind) rbp
  have gp : 0<G := OrderedRing.mul_pos lpos x2p
  have bp : 0<B := OrderedRing.mul_pos tpos gp
  have vp : 0<v := OrderedRing.mul_pos vpos βp
  have betaSmall : β+β≤ζ := by have := tiny sb; unfold β;grind
  have epsSmall : ε≤ζ := tiny2 (by grind) se
  have rbsmall : RB+RB+RB+RB≤1 := by
    have := tiny2 (show 0≤4*T*α by grind) srB
    unfold RB Rγ
    grind
  have rcsmall : RC+RC≤1 := by
    have := tiny2 (show 0≤12*T*α by grind) srC
    unfold RC RB Rγ;grind
  have bsmall : B+B+B+B≤1 := by
    have := tiny2 (show 0≤4*T*L by grind) seB
    unfold B G;grind
  have vsmall : v*T+v*T≤1 := by
    have := tiny sv
    unfold v β;grind
  have beta1 : β+β≤1 := by grind
  have eps1 : ε≤1 := by grind
  have gfit : G+G≤x*β := by
    unfold β G
    have h := OrderedRing.mul_le_mul_of_nonneg_right (show L+L≤M by unfold M;grind) (by grind : 0≤x*x)
    grind
  have gβ : G≤β := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left x1 (by grind : 0≤β*x)
    have h' := OrderedRing.mul_le_mul_of_nonneg_right x1 (by grind : 0≤β)
    grind
  have xβ : x≤β := by
    unfold β
    have h := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤M by unfold M;grind) xn
    grind
  have Bv : B≤T*β := OrderedRing.mul_le_mul_of_nonneg_left gβ (by grind)
  have star : B+B+B+B+(G+G)≤(4*T+2)*β := by grind
  have star1 : B+B+B+B+(G+G)≤1 := by
    have h := tiny svB
    have f : (4*T+2)*β≤ζ := by unfold β;grind
    grind
  have rlim : 2*((1+4*RB)*Rγ+4*RB)≤coefficient T ε 1 := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (show 1+4*RB≤2 by grind) (by grind : 0≤Rγ)
    have e : coefficient T ε 1=(4+8*T)*Rγ := by
      rw [coefficient_one]
      unfold ε E Rγ
      have u : T⁻¹*T=1 := Field.inv_mul_cancel (by grind)
      grind
    rw [e]
    unfold RB
    grind
  have elimBound : coefficient T ε 4≤G := by
    have h := OrderedScale.rad_linear (show 0≤ε by grind) eps1 4
    have h' : rad ε 4≤15*ε := by
      have e : (2:K)^4-1=15 := by grind [pow_succ]
      rw [e] at h; exact h
    unfold coefficient
    have g := OrderedRing.mul_le_mul_of_nonneg_left h' (Field.IsOrdered.inv_nonneg_iff.mpr (by grind : 0≤T))
    have e : T⁻¹*T=1 := Field.inv_mul_cancel (by grind)
    have eq : T⁻¹*(15*ε)=G := by
      calc
        T⁻¹*(15*ε)=(T⁻¹*T)*(15*E*(x*x)) := by unfold ε;grind only
        _=G := by rw [e,one_mul]
    rwa [eq] at g
  have radb := OrderedScale.rad_linear (show 0≤β+β by grind) beta1 4
  have radBound : rad (β+β) 4≤30*β := by
    have e : (2:K)^4-1=15 := by grind [pow_succ]
    rw [e] at radb; grind
  have vbound : inflate (β+β) (B+B+B+B+(G+G)) 4≤v := by
    let u := B+B+B+B+(G+G)
    have z := OrderedRing.mul_le_mul_of_nonneg_right radBound (show 0≤1+u by unfold u;grind)
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show 1+u≤2 by unfold u;grind) (show 0≤30*β by grind)
    change inflate (β+β) u 4≤v
    have eq : inflate (β+β) u 4=rad (β+β) 4*(1+u)+u := by unfold inflate rad;grind
    rw [eq]
    unfold v V
    grind
  have pc : (v+v)+(v+v)+T*(v+v)*(v+v)≤coefficient T δ 1 := by
    have g := OrderedRing.mul_le_mul_of_nonneg_right (show 2*v*T≤1 by grind) (show 0≤2*v by grind)
    have f : 8*v≤ζ := by have := tiny spref; unfold v β;grind
    grind
  refine ⟨b,ε,β,by omega,by grind,by grind,εp,?_⟩
  intro d w P hub
  have sumctrl {c : K} (cp : 0≤c) : sum (d+1) (fun j=>c*r.val^(w j))≤T*c := by
    rw [sum_scalar_mul]
    have h := OrderedRing.mul_le_mul_of_nonneg_left P.st cp
    grind
  have roundcaps (j : Fin (d+1)) :
      r.val^(b+b+w j)≤(Rγ*r.val^(w j)+Rγ*r.val^(w j))*(1-r.val) := by
    rw [pow_add,pow_add]
    have h := OrderedRing.mul_le_mul_of_nonneg_right am (show 0≤(x*x)*r.val^(w j) from
      OrderedRing.mul_nonneg (by grind) (power_nonneg r.property _))
    have hh := OrderedRing.mul_nonneg (show 0≤Rγ*r.val^(w j) by
      exact OrderedRing.mul_nonneg (by grind) (power_nonneg r.property _)) (show 0≤1-r.val by have := rl;grind)
    change x*x*r.val^(w j)≤_
    unfold Rγ at *
    grind
  refine ⟨{
    input := { P with dp := εp }
    output := P
    hub := hub
    positive := by omega
    depth := by omega
    cap := by grind
    ep := by grind
    rc := xβ
    roundB := RB
    roundC := RC
    roundγ := Rγ
    roundgp := by grind
    roundcaps := roundcaps
    roundtotal := sumctrl (by grind)
    roundsmall := rbsmall
    roundcp := by grind
    roundcx := ?_
    roundcsmall := rcsmall
    roundlimit := by grind
    edgeγ := G
    edgeB := B
    edgegp := by grind
    edgecap := elimBound
    edgetotal := sumctrl (by grind)
    edgesmall := bsmall
    edgefit := gfit
    edgele := gβ
    vertex := v
    vertexp := by grind
    vertexcap := vbound
    vertexinput := ?_
    vertexsmall := vsmall
    prefixcap := pc
    lettercap := et
    radius := by decide }⟩
  · have q := OrderedRing.mul_le_mul_of_nonneg_right (show 1+4*RB≤2 by grind) (show 0≤RB by grind)
    unfold RC
    grind
  · have q := OrderedRing.mul_le_mul_of_nonneg_right (show 1≤V by unfold V;grind) (show 0≤β by grind)
    unfold v
    grind


/-- Uniform two-scale selection in the order actually needed by
short-period extraction. No cutoff varies with the extracted rank. -/
theorem nested_uniform (arch : Arch K)
    (rp : 0<r.val) (rl : r.val<1) (tp : 1≤T) (dp : 0<δ) :
    ∃ b₁ b₂ β₁ β₂ ε₁ ε₂ η, b₁+b₁≤b₂ ∧
      β₂+β₂≤coefficient T ε₁ 1 ∧ coefficient T ε₂ 1≤coefficient T δ 1 ∧
      a≤b₁ ∧ a≤b₂ ∧ 0<ε₁ ∧ 0<ε₂ ∧
      ∀ (d : Nat) (w : Fin (d+1)→Nat), Data (r:=r) w T δ → w 0=0 →
        Nonempty (Params w r T ε₁ δ β₁ η a b₁ 6 1 1) ∧
        Nonempty (Params w r T ε₂ δ β₂ η a b₂ 6 1 1) := by
  let η := coefficient T δ 1
  have tpos : 0<T := by grind
  have ep : 0<η := by
    unfold η
    rw [coefficient_one]
    exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr tpos) dp
  obtain ⟨b₁,ε₁,β₁,b1a,_,_,e1p,P₁⟩ := scalar_uniform (a:=a) arch rp rl tp dp (IsPreorder.le_refl η) ep (IsPreorder.le_refl η) a
  let γ := coefficient T ε₁ 1
  have gp : 0<γ := by
    unfold γ
    rw [coefficient_one]
    exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr tpos) e1p
  let z := if η≤γ then η else γ
  have zp : 0<z := by unfold z;split <;> grind
  have ze : z≤η := by unfold z;split <;> grind
  have zg : z≤γ := by unfold z;split <;> grind
  let lam := if z≤δ then z else δ
  have lp : 0<lam := by unfold lam;split <;> grind
  have le : lam≤η := by unfold lam;split <;> grind
  have lg : lam≤γ := by unfold lam;split <;> grind
  have ld : lam≤δ := by unfold lam;split <;> grind
  obtain ⟨b₂,ε₂,β₂,dep,hβ,hε,e2p,P₂⟩ :=
    scalar_uniform (a:=a) arch rp rl tp dp (IsPreorder.le_refl η) lp le (b₁+b₁)
  refine ⟨b₁,b₂,β₁,β₂,ε₁,ε₂,η,dep,?_,?_,b1a,by omega,e1p,e2p,?_⟩
  · exact IsPreorder.le_trans _ _ _ hβ lg
  · rw [coefficient_one,coefficient_one]
    exact OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ hε ld)
      (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
  · intro d w P hub
    exact ⟨P₁ d w P hub,P₂ d w P hub⟩
#print axioms nested_uniform
end SFTDimension.UniformWeightedScales

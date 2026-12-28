import SFTDimension.RectEmbeddedPerron

/-! A uniform conditional high-precision completion in a fixed active
board. This discharges the analytic path and physical signed route as
inputs, but does not construct the low route or the exact certificates. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open AnalyticRoots JointTracking AnalyticJointError ActiveBoard
open AnalyticStableTrack PolynomialEval StableFactorInverse PerronRootLift PerronAppend
open PerronComparisonTrace LayerSymbol.Poly LayerSymbol.Laws
open IntegralRounding (magnitude power_nonneg)
open AnalyticSpareBounds Rectangle Rectangle.Positive
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {a d : Nat} {ρ : K} {r : {x : K // 0≤x}}
local infixl:70 " ⊙ " => SeriesDeterminant.compose
local infixl:65 " -ₘ " => AnalyticMatrix.sub

/-- All scales depend only on scalar bounds, not on the eventual
reference or chart. -/
theorem uniform_envelope (arch : Arch K) {q b c : K}
    (qp : 0<q) (q1 : q<1) (bp : 0≤b) (cp : 0≤c) (N : Nat) :
    ∃ h : Nat, N≤h ∧ 0<h ∧ ∃ e : K, 0<e ∧ e≤1 ∧
      b*e*b + rad ((b+b)*q^h) 4*(b*c*b)≤1 := by
  have p : 0≤b*b := OrderedRing.mul_nonneg bp bp
  obtain ⟨e,ep,eb⟩ := arch.small (1/2) (by grind : (0:K)<1/2) (b*b) p
  have t : 0≤b*c*b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp cp) bp
  have s : 0≤15*(b*c*b) := OrderedRing.mul_nonneg (by grind) t
  obtain ⟨x,xp,xb⟩ := arch.small (1/2) (by grind : (0:K)<1/2) (15*(b*c*b)) s
  let δ := if x≤1 then x else 1
  have δp : 0<δ := by unfold δ; split <;> grind
  have δ1 : δ≤1 := by unfold δ; split <;> grind
  have δx : δ≤x := by unfold δ; split <;> grind
  have rp := Preorder.le_of_lt qp
  obtain ⟨h,hh,dh⟩ := choose_split (K:=K) arch rp q1
    (show 0≤b+b by grind) δp (max N 1)
  have nh : N≤h := Nat.le_trans (Nat.le_max_left _ _) hh
  let ε := if e≤1 then e else 1
  have εp : 0<ε := by unfold ε; split <;> grind
  have ε1 : ε≤1 := by unfold ε; split <;> grind
  have εe : ε≤e := by unfold ε; split <;> grind
  have eb' : b*b*ε≤1/2 := IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_left εe p) eb
  refine ⟨h,nh,by omega,ε,εp,ε1,?_⟩
  have it : ((b+b)*q^h)≤δ := dh
  have itp : 0≤((b+b)*q^h) := OrderedRing.mul_nonneg (by grind) (power_nonneg rp h)
  have radb := rad_linear itp (IsPreorder.le_trans _ _ _ it δ1) 4
  have k : ((2:K)^4-1)=15 := by grind
  rw [k] at radb
  have r1 := OrderedRing.mul_le_mul_of_nonneg_right radb t
  have r2 := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ it δx) s
  have r3 : rad (((b+b)*q^h)) 4*(b*c*b) ≤ 1/2 := by
    apply IsPreorder.le_trans _ _ _ r1
    have eq1 : 15*((b+b)*q^h)*(b*c*b)=
      (15*(b*c*b))*((b+b)*q^h) := by
      rw [mul_assoc,CommSemiring.mul_comm (((b+b)*q^h)),←mul_assoc]
    rw [eq1]
    exact IsPreorder.le_trans _ _ _ r2 xb
  have eq2 : b*ε*b=(b*b)*ε := by rw [mul_assoc,CommSemiring.mul_comm ε,←mul_assoc]
  rw [eq2]
  have z := OrderedAdd.add_le_add eb' r3
  exact IsPreorder.le_trans _ _ _ z (by grind)

/-- Identity extension costs at most two additional units in the
row-mass bound, independently of the size of the ambient board. -/
theorem padded_triple_norm {F : M Int (a+1)} {B : K}
    (B1 : 1≤B) (Fb : NormBound r.val B (castMatrix (K:=K) F))
    (ι : Fin (a+1+1+2) → Fin d) (inj : Function.Injective ι) :
    NormBound r.val (B+2) (castMatrix (K:=K) (ActiveBoard.pad ι (tripleIntegral F))) := by
  rw [cast_pad ι inj,cast_triplePad]
  have n : NormBound r.val B (triplePad (castMatrix (K:=K) F)) :=
    appendSlot_norm B1 (appendSlot_norm B1 (appendSlot_norm B1 Fb))
  have e := ActiveBoard.embed_norm ι inj r.property (by grind : 0≤B+1)
    (norm_sub r.property n (norm_I r.val))
  unfold ActiveBoard.pad
  exact norm_mono (norm_add r.property (norm_I r.val) e) (by grind)

namespace ProtectedHub

theorem uniform_family_logical (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {τ : K} (tp : 0<τ)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (h : Nat) {B den : K} (B1 : 1≤B) (dp : 0<den) (o : Fin (a+1)) :
    ∃ (b : Nat) (e₀ : K), 4*h≤b ∧ 0<e₀ ∧
      ∀ (F : M Int (a+1)) (Z A : Fin (a+1) → Fin (a+1) → K),
      Polynomial (castMatrix (K:=K) F) → DeepMatrix 1 (castMatrix (K:=K) F) →
      det (castMatrix (K:=K) F)=normalized ρ f →
      MatrixEval ρ (castMatrix (K:=K) F) Z →
      MatrixEval ρ (SeriesAdjugate.adjugate (castMatrix (K:=K) F)) A →
      den≤magnitude (A o o) → NormBound r.val B (castMatrix (K:=K) F) →
      ∃ (w : Fin (a+1) → K), w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      ∀ (X : M Int (a+1))
        (_px : Polynomial (castMatrix (K:=K) X)) (_dx : DeepMatrix 1 (castMatrix (K:=K) X))
        (_tx : det (castMatrix (K:=K) X)=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub (castMatrix (K:=K) X) (castMatrix F)))
        (_eb : NormBound r.val e₀ (sub (castMatrix (K:=K) X) (castMatrix F)))
        (U V' : Unit K (a+1) r) (C : Fin (a+1) → Fin (a+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V')
        (_comp : compose (castMatrix (K:=K) F) V'.f=compose U.f (castMatrix X))
        (_ue : MatrixEval ρ U.f C) (_pos : 0<PerronDivision.rowMul w C o)
        (_tr : Triple (Fin (a+1))) (u v : W (Fin (a+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=U⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=V'⁻¹)
        {d : Nat} {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
        (ι : Fin (a+1+1+2) → Fin d) (_inj : Function.Injective ι) (_act : ∀ i, T.Active (ι i)),
        ∃ l, H.LogicalRoute h (ActiveBoard.pad ι (tripleIntegral X)) (ActiveBoard.pad ι (tripleIntegral F)) l ∧
          (∀ Y∈l, NormBound r.val (τ+(B+2)) (castMatrix (K:=K) Y)) ∧
          (∀ Y∈l, NormBound r.val τ (castMatrix (K:=K) (Y -ₘ ActiveBoard.pad ι (tripleIntegral F)))) := by
  obtain ⟨j,b,e₀,ja,jb,ep,C⟩ := uniform_original_family_trace
    (ArchFloor.floor arch) arch (2*h) hp hr rl tp factor (by grind : 0≤B) dp o
  refine ⟨b,e₀,by omega,ep,?_⟩
  intro F Z A pf df dt fv af aden Bf
  obtain ⟨w,wo,wz,span,C⟩ := C (castMatrix (K:=K) F) Z A pf df dt fv af aden Bf
  refine ⟨w,wo,wz,span,?_⟩
  intro X px dx tx late eb U V' Vev ud vd comp ue pos tr u v hu hv eu ev d L T V H ι inj act
  have t := C (castMatrix (K:=K) X) px dx tx late eb U V' Vev ud vd comp ue pos tr u v hu hv eu ev
  have t' := Trace.lower_delay t (show 2*h≤j from ja)
  have pres : presentation (castMatrix (K:=K) X) U V'=castMatrix F := by
    unfold presentation
    rw [←mul_assocM,←comp,mul_assocM,V'.right,right_id]
  have target : presentation (triplePad (castMatrix (K:=K) X))
      (stable (appendUnit U)) (stable (appendUnit V'))=triplePad (castMatrix F) := by
    unfold triplePad
    rw [presentation_stable]
    unfold presentation
    change stable_matrix (compose (appendSlot U.f) (compose (appendSlot (castMatrix X)) (appendSlot V'.g)))=_
    rw [←appendSlot_compose,←appendSlot_compose]
    exact congrArg (fun M => stable_matrix (appendSlot M)) pres
  change Trace (triplePad (castMatrix (K:=K) X)) (triplePad (castMatrix (K:=K) F)) (2*h) τ (stable (appendUnit U)) (stable (appendUnit V')) at t'
  rw [←cast_triplePad,←cast_triplePad] at t'
  rw [←cast_triplePad,←cast_triplePad] at target
  exact H.embedded_logical_endpoint ι inj act (Preorder.le_of_lt tp) t' target (padded_triple_norm B1 Bf ι inj)


/-- Conditional actual time-one conjugacy from common bounded
preparation, a controlled low prefix, and exact high certificates. -/
theorem uniform_family_completion (arch : Arch K)
    (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (N : Nat) {B den D : K} (B1 : 1≤B) (dp : 0<den) (Dp : 0≤D) (o : Fin (a+1)) :
    ∃ (h b : Nat) (e₀ : K), N≤h ∧ 0<h ∧ 4*h≤b ∧ 0<e₀ ∧
      ∀ (F : M Int (a+1)) (Z A : Fin (a+1) → Fin (a+1) → K),
      Polynomial (castMatrix (K:=K) F) → DeepMatrix 1 (castMatrix (K:=K) F) →
      det (castMatrix (K:=K) F)=normalized ρ f →
      MatrixEval ρ (castMatrix (K:=K) F) Z →
      MatrixEval ρ (SeriesAdjugate.adjugate (castMatrix (K:=K) F)) A →
      den≤magnitude (A o o) → NormBound r.val B (castMatrix (K:=K) F) →
      ∃ (w : Fin (a+1) → K), w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      ∀ (X : M Int (a+1))
        (_px : Polynomial (castMatrix (K:=K) X)) (_dx : DeepMatrix 1 (castMatrix (K:=K) X))
        (_tx : det (castMatrix (K:=K) X)=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub (castMatrix (K:=K) X) (castMatrix F)))
        (_eb : NormBound r.val e₀ (sub (castMatrix (K:=K) X) (castMatrix F)))
        (U V' : Unit K (a+1) r) (C : Fin (a+1) → Fin (a+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V')
        (_comp : compose (castMatrix (K:=K) F) V'.f=compose U.f (castMatrix X))
        (_ue : MatrixEval ρ U.f C) (_pos : 0<PerronDivision.rowMul w C o)
        (_tr : Triple (Fin (a+1))) (u v : W (Fin (a+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=U⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=V'⁻¹)
        {d : Nat} {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)
        (ι : Fin (a+1+1+2) → Fin d) (_inj : Function.Injective ι) (_act : ∀ i, T.Active (ι i))
        {m n : Nat} {A0 : Mat m m} {B0 : Mat n n} {u₀ : m≤d} {v₀ : n≤d}
        (J : Layout d) {R Q : Counts d}
        (_weight : supplyFieldWeight (K:=K) J=r.val)
        (_threshold : ∀ i : Edge d, J.bound 1 i<N)
        (_chart : H.ChartMass r.val D)
        (_proj : J.proj=L.project) (_bridge : J.bridge=H.bridge)
        (_src : Move (Rectangle.unit A0 u₀) (lab (J.old R)))
        (_dst : Move (Rectangle.unit B0 v₀) (lab (J.old Q)))
        (_resR : J.Reserves R) (_resQ : J.Reserves Q)
        (_assignR : ∀ i j n, L.old j=false → R ⟨i,j,n⟩=0)
        (_assignQ : ∀ i j n, L.old j=false → Q ⟨i,j,n⟩=0)
        (_original : V=adjacency R)
        (_moved : L.D (adjacency Q)=L.D V)
        (_same : ∀ i : Edge d, i.src=J.s ∨ i.src=J.r → R i=Q i)
        (_sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p)=V H.bridge.src (H.marked q))
        (_sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p)=V H.bridge.dst (H.marked q))
        (_target : ActiveBoard.pad ι (tripleIntegral F)=I -ₘ L.coarse (adjacency Q))
        {initial : Nat} {p : List (M Int d)} (_h0 : 0<initial)
        (_front : MatrixRoute H.bridge.src initial (I -ₘ adjacency (J.table R))
          (H.frame (ActiveBoard.pad ι (tripleIntegral X))) p)
        (_prefix_control : ∀ Y∈p, J.Close R (read_presentation Y) ∨ J.Close Q (read_presentation Y)),
        Topology.Conjugate A0 B0 := by
  obtain ⟨h,Nh,hp',τ,tp,τ1,env⟩ := uniform_envelope arch (Preorder.lt_trans hp hr) rl
    Dp (show 0≤B+3 by grind) N
  obtain ⟨b,e₀,bh,ep,H⟩ := uniform_family_logical arch hp hr rl tp factor h B1 dp o
  refine ⟨h,b,e₀,Nh,hp',bh,ep,?_⟩
  intro F Z A pf df dt fv af aden Bf
  obtain ⟨w,wo,wz,span,H⟩ := H F Z A pf df dt fv af aden Bf
  refine ⟨w,wo,wz,span,?_⟩
  intro X px dx tx late eb U V' Vev ud vd comp ue pos tr u v hu hv eu ev d L T V C ι inj act
    m n A0 B0 u₀ v₀ J R Q weight threshold chart proj bridge src dst resR resQ assignR assignQ
    original moved same sameS sameR target initial p h0 front prefix_control
  obtain ⟨l,route,bd,near⟩ := H X px dx tx late eb U V' Vev ud vd comp ue pos tr u v hu hv eu ev C ι inj act
  rw [target] at route near
  have pol : Polynomial V := by
    rw [original]; exact assigned_polynomial L J proj resR assignR
  apply C.field_completion_from J proj bridge src dst resR resQ assignQ original moved same sameS sameR pol
    (show 0≤B+3 by grind) (Preorder.le_of_lt tp) Dp
    (by rw [weight]; exact chart)
    (fun i=>Nat.lt_of_lt_of_le (threshold i) Nh) hp'
    (by rw [weight]; exact env)
    assignR h0 front prefix_control route
  · intro Y Yl
    rw [weight]
    exact norm_mono (bd Y Yl) (by grind)
  · intro Y Yl
    rw [weight]
    exact near Y Yl

#print axioms uniform_family_completion

#print axioms uniform_family_logical
end ProtectedHub
end SFTDimension.HubChart

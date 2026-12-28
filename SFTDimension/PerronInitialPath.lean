import SFTDimension.PerronInitialCorrection
import SFTDimension.PerronPathLift
import SFTDimension.ConcreteScale
import SFTDimension.AnalyticJointError

/-! Contraction of an actual small two-presentation correction. The
error envelope for the presentation is independent of delay and degree.
The correction alone need not have an integral endpoint. -/
namespace SFTDimension.PerronInitialPath
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PolynomialEval PerronInitialCorrection PerronPathLift StableFactorInverse
open AnalyticJointError PerronRootLift PerronLift
open IntegralRounding (magnitude)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

/-- The extension outside [0,1] is immaterial to UniformAbs. -/
noncomputable def contract (u : Unit K d r) (s : K) : Unit K d r := by
  classical
  exact if hs : OnInterval s then Unit.dilation s hs.1 hs.2 u else 1

theorem contract_eval (u : Unit K d r) {s : K} (hs : OnInterval s) :
    contract u s=Unit.dilation s hs.1 hs.2 u := by
  unfold contract; rw [dif_pos hs]

theorem contract_one (u : Unit K d r) : contract u 1=u := by
  have t : OnInterval (1:K) := ⟨OrderedRing.zero_le_one,by grind⟩
  rw [contract_eval u t]
  apply AnalyticMatrix.Unit.ext
  funext i j n
  change u.f i j n*(1:K)^n=u.f i j n
  rw [one_pow,mul_one]

theorem contract_zero (u : Unit K (d+1) r) (hh : 0<h) (hl : DeepSL h u) :
    contract u 0=1 := by
  have t : OnInterval (0:K) := ⟨by grind,OrderedRing.zero_le_one⟩
  rw [contract_eval u t]
  apply AnalyticMatrix.Unit.ext
  funext i j n
  change u.f i j n*(0:K)^n=I i j n
  cases n with
  | zero =>
    rw [pow_zero,mul_one,hl.1 i j 0 hh]
    unfold I identity; split <;> rfl
  | succ n =>
    rw [pow_succ,mul_zero,mul_zero]
    unfold I identity; split <;> rfl

theorem contract_deep (u : Unit K (d+1) r) (hl : DeepSL h u) (s : K) (hs : OnInterval s) :
    DeepSL h (contract u s) := by
  rw [contract_eval u hs]
  refine ⟨deep_dilate s hl.1,?_⟩
  change det (dilate s u.f)=unit K
  rw [dilate_det,hl.2,scalar_dilate_unit]

theorem contract_abs (arch : Arch K) (u : Unit K d r) : UniformAbs (contract u) := by
  obtain ⟨B,bp,Bf,Bg⟩ := u.bounded
  constructor
  · refine ⟨B,bp,fun s hs=>?_⟩
    rw [contract_eval u hs]
    exact ⟨dilate_norm hs.1 hs.2 r.property Bf,dilate_norm hs.1 hs.2 r.property Bg⟩
  · intro ε ep
    obtain ⟨η,ηp,H⟩ := dilate_uniform arch r.property u.f bp Bf ε ep
    obtain ⟨ζ,ζp,G⟩ := dilate_uniform arch r.property u.g bp Bg ε ep
    let a := if η≤ζ then η else ζ
    have ap : 0<a := by unfold a; split <;> grind
    have aη : a≤η := by unfold a; split <;> grind
    have aζ : a≤ζ := by unfold a; split <;> grind
    refine ⟨a,ap,fun s t hs ht st=>?_⟩
    rw [contract_eval u hs,contract_eval u ht]
    exact ⟨H t s ht.1 ht.2 hs.1 hs.2 (by grind),G t s ht.1 ht.2 hs.1 hs.2 (by grind)⟩

theorem contract_dev (u : Unit K d r) {δ : K}
    (f : NormBound r.val δ (sub u.f I)) (g : NormBound r.val δ (sub u.g I))
    (s : K) (hs : OnInterval s) :
    NormBound r.val δ (sub (contract u s).f I) ∧
    NormBound r.val δ (sub (contract u s).g I) := by
  rw [contract_eval u hs]
  have t := dilate_norm hs.1 hs.2 r.property f
  have v := dilate_norm hs.1 hs.2 r.property g
  rw [dilate_sub,dilate_I] at t v
  exact ⟨t,v⟩



/-- Common comparison scales before a bounded reference is selected. -/
theorem align_family_path (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f)
    {B den : K} (Bp : 0≤B) (dp : 0<den) (o : Fin (d+1)) :
    ∃ (η C c : K), 0<η ∧ η≤1 ∧ 0≤C ∧ 1≤c ∧
      ∀ (F : M K (d+1)) (V A : Fin (d+1) → Fin (d+1) → K),
      Polynomial F → DeepMatrix 1 F → det F=normalized ρ f →
      MatrixEval ρ F V → MatrixEval ρ (SeriesAdjugate.adjugate F) A →
      den≤magnitude (A o o) → NormBound r.val B F →
      ∃ (w : Fin (d+1) → K), w o=1 ∧ PerronDivision.rowMul w V=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) → NormBound r.val e (sub X F) →
      ∃ L R : K → Unit K (d+1) r,
        UniformAbs L ∧ UniformAbs R ∧ L 0=1 ∧ R 0=1 ∧
        compose F (R 1).f=compose (L 1).f X ∧
        (∃ (v : Fin (d+1) → K) (W P Q : Fin (d+1) → Fin (d+1) → K),
          v o=1 ∧ MatrixEval ρ X W ∧ PerronDivision.rowMul v W=(fun _=>0) ∧
          (∀ z, PerronDivision.rowMul z W=(fun _=>0) → ∃ k : K,z=(fun j=>k*v j)) ∧
          MatrixEval ρ (L 1).f P ∧ MatrixEval ρ (L 1).g Q ∧ PerronDivision.rowMul w P=v ∧
          PerronDivision.rowMul v Q=w) ∧
        Polynomial (L 1).f ∧ Polynomial (L 1).g ∧
        ∀ s, OnInterval s → DeepSL h (L s) ∧ DeepSL h (R s) ∧
          NormBound r.val c (presentation X (L s) (R s)) ∧
          NormBound r.val (C*e) (sub (presentation X (L s) (R s)) F) := by
  obtain ⟨η,C₀,ηp,η1,C₀p,H⟩ := align_family_data arch hp hr factor Bp dp o
  let b := B+1
  have bp : 0≤b := by unfold b; have := OrderedRing.zero_le_one (R:=K); grind
  let C := 1+(C₀+C₀+C₀*C₀)*b
  have Dp : 0≤C₀+C₀+C₀*C₀ := by have := OrderedRing.mul_nonneg C₀p C₀p; grind
  have Cp : 0≤C := by unfold C; have := OrderedRing.mul_nonneg Dp bp; grind
  let c := B+C+1
  have c1 : 1≤c := by unfold c; grind
  refine ⟨η,C,c,ηp,η1,Cp,c1,?_⟩
  intro F V A pf df dt fv af aden Bf
  obtain ⟨w,wn,wv,ws,G⟩ := H F V A pf df dt fv af aden Bf
  refine ⟨w,wn,wv,ws,?_⟩
  intro h X e hh ep eη px dx tx late eb
  obtain ⟨L,R,ld,rd,eq,ev,lp,lg,lfb,lgb,rfb,rgb⟩ := G h X e hh ep eη px dx tx late eb
  refine ⟨contract L,contract R,contract_abs arch L,contract_abs arch R,
    contract_zero L hh ld,contract_zero R hh rd,?_,?_,?_,?_,?_⟩
  · rwa [contract_one,contract_one]
  · rwa [contract_one]
  · rwa [contract_one]
  · rwa [contract_one]
  intro s hs
  refine ⟨contract_deep L ld s hs,contract_deep R rd s hs,?_,?_⟩
  all_goals
    have dl := contract_dev L lfb lgb s hs
    have dr := contract_dev R rfb rgb s hs
    have rad : AnalyticMatrix.rad (C₀*e) 1=C₀*e := by
      unfold AnalyticMatrix.rad; rw [pow_succ,pow_zero,one_mul]; grind
    have hL : SymBall (C₀*e) 1 (contract L s) := by
      unfold SymBall; rwa [rad]
    have hR : SymBall (C₀*e) 1 (contract R s) := by
      unfold SymBall; rwa [rad]
    have Xb : NormBound r.val b X := by
      rw [←add_sub F X]
      exact norm_mono (norm_add r.property Bf eb) (by unfold b; grind)
    have E := presentation_error (OrderedRing.mul_nonneg C₀p ep) bp Xb hL hR
    rw [rad] at E
    have e1 : e≤1 := by grind
    have ee : e*e≤e := by
      have := OrderedRing.mul_le_mul_of_nonneg_right e1 ep; grind
    have t := OrderedRing.mul_le_mul_of_nonneg_left ee (OrderedRing.mul_nonneg C₀p C₀p)
    have ss := OrderedRing.mul_le_mul_of_nonneg_right (show C₀*e+C₀*e+C₀*e*(C₀*e)≤(C₀+C₀+C₀*C₀)*e by grind) bp
    have q := norm_mono E (show (C₀*e+C₀*e+C₀*e*(C₀*e))*b≤(C₀+C₀+C₀*C₀)*b*e by grind)
    have rev : sub (presentation X (contract L s) (contract R s)) F =
        add (sub (presentation X (contract L s) (contract R s)) X) (sub X F) := by
      funext i j n; unfold sub add neg; grind
    have near : NormBound r.val (C*e) (sub (presentation X (contract L s) (contract R s)) F) := by
      rw [rev]
      apply norm_mono (norm_add r.property q eb)
      unfold C; grind
    first | exact near
          | rw [←add_sub F (presentation X (contract L s) (contract R s))]
            exact norm_mono (norm_add r.property Bf near) (by
              have := OrderedRing.mul_le_mul_of_nonneg_left e1 Cp
              unfold c; grind)

/-- Fixed reference specialization. -/
theorem align_path_uniform (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (V A : Fin (d+1) → Fin (d+1) → K) (o : Fin (d+1))
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F V) (af : MatrixEval ρ (SeriesAdjugate.adjugate F) A) (ane : A o o≠0) :
    ∃ (w : Fin (d+1) → K) (η C c : K), w o=1 ∧ PerronDivision.rowMul w V=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      0<η ∧ η≤1 ∧ 0≤C ∧ 1≤c ∧ ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) → NormBound r.val e (sub X F) →
      ∃ L R : K → Unit K (d+1) r,
        UniformAbs L ∧ UniformAbs R ∧ L 0=1 ∧ R 0=1 ∧
        compose F (R 1).f=compose (L 1).f X ∧
        (∃ (v : Fin (d+1) → K) (W P Q : Fin (d+1) → Fin (d+1) → K),
          v o=1 ∧ MatrixEval ρ X W ∧ PerronDivision.rowMul v W=(fun _=>0) ∧
          (∀ z, PerronDivision.rowMul z W=(fun _=>0) → ∃ k : K,z=(fun j=>k*v j)) ∧
          MatrixEval ρ (L 1).f P ∧ MatrixEval ρ (L 1).g Q ∧ PerronDivision.rowMul w P=v ∧
          PerronDivision.rowMul v Q=w) ∧
        Polynomial (L 1).f ∧ Polynomial (L 1).g ∧
        ∀ s, OnInterval s → DeepSL h (L s) ∧ DeepSL h (R s) ∧
          NormBound r.val c (presentation X (L s) (R s)) ∧
          NormBound r.val (C*e) (sub (presentation X (L s) (R s)) F) := by
  obtain ⟨B,Bp,Bf⟩ := polynomial_bound F r.val r.property pf
  have cp := PerronMinorStable.mag_pos ane
  obtain ⟨η,C,c,ηp,η1,Cp,c1,H⟩ := align_family_path arch hp hr factor Bp cp o
  obtain ⟨w,wo,wv,span,G⟩ := H F V A pf df dt fv af (IsPreorder.le_refl _) Bf
  exact ⟨w,η,C,c,wo,wv,span,ηp,η1,Cp,c1,G⟩


#print axioms align_path_uniform
end SFTDimension.PerronInitialPath

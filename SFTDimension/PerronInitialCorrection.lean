import SFTDimension.PerronInitialShear

/-! Initial correction between two close polynomial presentations.
The Perron-zero numerator cancellation and the minor estimates are
uniform over the delay and the degree of the perturbed presentation. -/
namespace SFTDimension.PerronInitialCorrection
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable
open PerronInitialShear PerronLift StableFactorInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem coeff_zero_after (P : List K) {n : Nat} (h : P.length≤n) :
    PerronDivision.coeff P n=0 := by
  induction P generalizing n with
  | nil => rfl
  | cons a P ih =>
    cases n with
    | zero => simp at h
    | succ n => exact ih (by simp at h; omega)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem finite_uniform (l : Nat) (P : Fin l → Nat → Prop)
    (H : ∀ i, ∃ N, ∀ n, N≤n → P i n) :
    ∃ N, ∀ i n, N≤n → P i n := by
  induction l with
  | zero => exact ⟨0,fun i=>Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨N,hN⟩ := ih (fun i=>P i.castSucc) (fun i=>H i.castSucc)
    obtain ⟨M,hM⟩ := H (Fin.last l)
    refine ⟨max N M,fun i n h=>?_⟩
    cases i using Fin.lastCases with
    | last => exact hM n (by omega)
    | cast i => exact hN i n (by omega)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem eval_polynomial {G : M K d} {U : Fin d → Fin d → K} (ev : MatrixEval ρ G U) :
    Polynomial G := by
  have p := finite_uniform d (fun i N=>∀ j n, N≤n → G i j n=0) ?_
  · obtain ⟨N,hN⟩ := p
    exact ⟨N,fun i j n hn=>hN i N (by omega) j n hn⟩
  · intro i
    have H j : ∃ N,∀ n, N≤n → G i j n=0 := by
      obtain ⟨P,e,_⟩ := ev i j
      exact ⟨P.length,fun n hn=>e ▸ coeff_zero_after P hn⟩
    obtain ⟨N,hN⟩ := finite_uniform d (fun j n=>G i j n=0) H
    exact ⟨N,fun n hn j k hk=>hN j k (by omega)⟩


/-- Common comparison constants for a bounded fixed-rank family with a
uniform positive lower bound on the magnitude of the selected cofactor. -/
theorem align_family_data (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f)
    {B c : K} (Bp : 0≤B) (cp : 0<c) (o : Fin (d+1)) :
    ∃ (η C : K), 0<η ∧ η≤1 ∧ 0≤C ∧
      ∀ (F : M K (d+1)) (V A : Fin (d+1) → Fin (d+1) → K),
      Polynomial F → DeepMatrix 1 F → det F=normalized ρ f →
      MatrixEval ρ F V → MatrixEval ρ (adjugate F) A → c≤magnitude (A o o) → NormBound r.val B F →
      ∃ (w : Fin (d+1) → K), w o=1 ∧ PerronDivision.rowMul w V=(fun _=>0) ∧
       (∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
       ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) →
      NormBound r.val e (sub X F) →
      ∃ L R : Unit K (d+1) r, DeepSL h L ∧ DeepSL h R ∧
        compose F R.f=compose L.f X ∧
        (∃ (v : Fin (d+1) → K) (W P Q : Fin (d+1) → Fin (d+1) → K),
          v o=1 ∧ MatrixEval ρ X W ∧ PerronDivision.rowMul v W=(fun _=>0) ∧
          (∀ z, PerronDivision.rowMul z W=(fun _=>0) → ∃ k : K,z=(fun j=>k*v j)) ∧
          MatrixEval ρ L.f P ∧ MatrixEval ρ L.g Q ∧ PerronDivision.rowMul w P=v ∧
          PerronDivision.rowMul v Q=w) ∧
        Polynomial L.f ∧ Polynomial L.g ∧
        NormBound r.val (C*e) (sub L.f I) ∧ NormBound r.val (C*e) (sub L.g I) ∧
        NormBound r.val (C*e) (sub R.f I) ∧ NormBound r.val (C*e) (sub R.g I) := by
  have ρp : 0≤ρ := by grind
  have ρr : ρ≤r.val := by grind
  have root : Eval ρ (normalized ρ f) 0 := normalized_root factor hp
  obtain ⟨η,Cj,ηp,η1,Cjp,H⟩ := minor_family_uniform arch ρp ρr Bp cp o
  let b := B+1
  have b1 : 1≤b := by unfold b; grind
  have bp : 0≤b := by have := OrderedRing.zero_le_one (R:=K); unfold b; grind
  let M := ((d+1:Nat):K)*detCap b (d+1)
  have Mp : 0≤M := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (detCap_nonneg bp _)
  let a := M*c⁻¹
  have ap : 0≤a := OrderedRing.mul_nonneg Mp (by
    have := Field.IsOrdered.inv_pos_iff.mpr cp; grind)
  let S := shearCap (d+1) a Cj
  have Sp : 0≤S := shearCap_nonneg _ ap Cjp
  obtain ⟨D,Dp,U⟩ := lift_root_uniform arch hp hr factor d
  let Z := D*(M*(S*b+1))
  have Zu : 0≤S*b+1 := by have := OrderedRing.mul_nonneg Sp bp; grind
  have Zp : 0≤Z := OrderedRing.mul_nonneg Dp (OrderedRing.mul_nonneg Mp Zu)
  let C := S+Z
  refine ⟨η,C,ηp,η1,by unfold C; grind,?_⟩
  intro F V A pf df dt fv af aden Bf
  obtain ⟨JF,w,FD,Jb⟩ := H F A pf Bf af aden F V 0 (by grind) (by grind) pf df (dt ▸ root) fv
    (by rw [sub_self]; exact norm_zero _)
  have ws := span_from_minor o V JF w FD.normal FD.null FD.inv
  have Fb : NormBound r.val b F := norm_mono Bf (by unfold b; grind)
  have afb : NormBound r.val M (adjugate F) := adjugate_bound r.property b1 Fb
  have An : A o o≠0 := by
    intro z; rw [z,magnitude,if_pos (show (0:K)≤0 by grind)] at aden
    grind
  let v : Fin (d+1) → K := fun j=>(A o o)⁻¹*A o j
  have vn : v o=1 := by unfold v; rw [CommSemiring.mul_comm,Field.mul_inv_cancel An]
  have vz : PerronDivision.rowMul v V=fun _=>0 := by
    have q : PerronDivision.rowMul (A o) V=fun _=>0 :=
      congrFun (adjugate_null df (dt ▸ root) fv af) o
    unfold v; rw [PerronDivision.row_scale,q]; funext j; exact Semiring.mul_zero _
  obtain ⟨k,kv⟩ := ws v vz
  have k1 : k=1 := by
    have t := congrFun kv o
    rw [vn,FD.normal,mul_one] at t
    exact t.symm
  have vw : v=w := by rw [kv,k1]; funext j; exact one_mul _
  have wb : ∀ i,magnitude (w i)≤a := by
    intro i
    rw [←vw]
    unfold v a
    rw [mag_mul,CommSemiring.mul_comm]
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (eval_mass_bound ρp ρr af afb o i) (mag_nonneg _))
      (OrderedRing.mul_le_mul_of_nonneg_left (mag_lower_inv cp aden) Mp)
  refine ⟨w,FD.normal,FD.null,ws,?_⟩
  intro h X e hh ep eη px dx tx late eb
  obtain ⟨W,xv⟩ := matrix_eval_exists (ρ:=ρ) px
  obtain ⟨JX,v,xd,JXb⟩ := H F A pf Bf af aden X W e ep eη px dx (tx ▸ root) xv eb
  have vs := span_from_minor o W JX v xd.normal xd.null xd.inv
  obtain ⟨L,ld,⟨P,Q,pe,qe,le,ge⟩,lf,lg⟩ :=
    left_correction hp ρr o F X V W JX w v FD.normal FD.null xd fv xv late ap Cjp ep wb JXb eb
  obtain ⟨R,rd,re,_,_,rf,rg⟩ := U h F X V W w v hh pf px df dx dt tx fv xv ws vs
    FD.null xd.null late L P Q ld pe qe ⟨1,by rw [le]; funext j; grind⟩
    ⟨1,by rw [ge]; funext j; grind⟩
  have Xb : NormBound r.val b X := by
    rw [←add_sub F X]
    exact norm_mono (norm_add r.property Bf eb) (by unfold b; grind)
  have axb : NormBound r.val M (adjugate X) := adjugate_bound r.property b1 Xb
  have rev : NormBound r.val e (sub F X) := by
    rw [show sub F X=neg (sub X F) by
      funext i j n; unfold sub add neg; grind]
    exact norm_neg eb
  have E : 0≤(S*b+1)*e := OrderedRing.mul_nonneg Zu ep
  have nf : NormBound r.val (M*((S*b+1)*e)) (compose (adjugate F) (sub (compose L.f X) F)) := by
    rw [numerator_decomposition]
    apply norm_mul r.property E afb
    apply norm_mono (norm_add r.property (norm_mul r.property bp lf Xb) eb)
    change S*e*b+e≤(S*b+1)*e
    grind
  have ng : NormBound r.val (M*((S*b+1)*e)) (compose (adjugate X) (sub (compose L.g F) X)) := by
    rw [numerator_decomposition]
    apply norm_mul r.property E axb
    apply norm_mono (norm_add r.property (norm_mul r.property bp lg Fb) rev)
    change S*e*b+e≤(S*b+1)*e
    grind
  have fn := rf _ (OrderedRing.mul_nonneg Mp E) nf
  have gn := rg _ (OrderedRing.mul_nonneg Mp E) ng
  have eq : D*(M*((S*b+1)*e))=Z*e := by unfold Z; grind
  rw [eq] at fn gn
  have sC : S*e≤C*e := OrderedRing.mul_le_mul_of_nonneg_right (by unfold C; grind) ep
  have zC : Z*e≤C*e := OrderedRing.mul_le_mul_of_nonneg_right (by unfold C; grind) ep
  exact ⟨L,R,ld,rd,re,⟨v,W,P,Q,xd.normal,xv,xd.null,vs,pe,qe,le,ge⟩,
    eval_polynomial pe,eval_polynomial qe,norm_mono lf sC,norm_mono lg sC,norm_mono fn zC,norm_mono gn zC⟩

/-- Fixed reference specialization. -/
theorem align_uniform_data (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (V A : Fin (d+1) → Fin (d+1) → K) (o : Fin (d+1))
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F V) (af : MatrixEval ρ (adjugate F) A) (ane : A o o≠0) :
    ∃ (w : Fin (d+1) → K) (η C : K), w o=1 ∧ PerronDivision.rowMul w V=(fun _=>0) ∧
       (∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
       0<η ∧ η≤1 ∧ 0≤C ∧ ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) →
      NormBound r.val e (sub X F) →
      ∃ L R : Unit K (d+1) r, DeepSL h L ∧ DeepSL h R ∧
        compose F R.f=compose L.f X ∧
        (∃ (v : Fin (d+1) → K) (W P Q : Fin (d+1) → Fin (d+1) → K),
          v o=1 ∧ MatrixEval ρ X W ∧ PerronDivision.rowMul v W=(fun _=>0) ∧
          (∀ z, PerronDivision.rowMul z W=(fun _=>0) → ∃ k : K,z=(fun j=>k*v j)) ∧
          MatrixEval ρ L.f P ∧ MatrixEval ρ L.g Q ∧ PerronDivision.rowMul w P=v ∧
          PerronDivision.rowMul v Q=w) ∧
        Polynomial L.f ∧ Polynomial L.g ∧
        NormBound r.val (C*e) (sub L.f I) ∧ NormBound r.val (C*e) (sub L.g I) ∧
        NormBound r.val (C*e) (sub R.f I) ∧ NormBound r.val (C*e) (sub R.g I) := by
  obtain ⟨B,Bp,Bf⟩ := polynomial_bound F r.val r.property pf
  have cp := mag_pos ane
  obtain ⟨η,C,ηp,η1,Cp,H⟩ := align_family_data arch hp hr factor Bp cp o
  obtain ⟨w,wo,wv,span,G⟩ := H F V A pf df dt fv af (IsPreorder.le_refl _) Bf
  exact ⟨w,η,C,wo,wv,span,ηp,η1,Cp,G⟩


theorem align_uniform (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (V A : Fin (d+1) → Fin (d+1) → K) (o : Fin (d+1))
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F V) (af : MatrixEval ρ (adjugate F) A) (ane : A o o≠0) :
    ∃ η C : K, 0<η ∧ η≤1 ∧ 0≤C ∧ ∀ (h : Nat) (X : M K (d+1)) (e : K),
      0<h → 0≤e → e≤η → Polynomial X → DeepMatrix 1 X →
      det X=normalized ρ f → AnalyticMatrix.Delayed h (sub X F) →
      NormBound r.val e (sub X F) →
      ∃ L R : Unit K (d+1) r, DeepSL h L ∧ DeepSL h R ∧
        compose F R.f=compose L.f X ∧
        NormBound r.val (C*e) (sub L.f I) ∧ NormBound r.val (C*e) (sub L.g I) ∧
        NormBound r.val (C*e) (sub R.f I) ∧ NormBound r.val (C*e) (sub R.g I) := by
  obtain ⟨w,η,C,wn,wv,ws,ηp,η1,cp,H⟩ := align_uniform_data arch hp hr factor F V A o pf df dt fv af ane
  refine ⟨η,C,ηp,η1,cp,fun h X e hh ep eη px dx tx late eb=>?_⟩
  obtain ⟨L,R,ld,rd,re,_,_,_,lf,lg,rf,rg⟩ := H h X e hh ep eη px dx tx late eb
  exact ⟨L,R,ld,rd,re,lf,lg,rf,rg⟩

#print axioms align_uniform_data
#print axioms align_uniform
end SFTDimension.PerronInitialCorrection

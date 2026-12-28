import SFTDimension.WeightedPerronLift

/-! Uniform (in the matrix rank) exact two-sided comparison between
filtered polynomial presentations. Supply bounds on four actual
adjugates. These bounds are not assumed for a growing unweighted family. -/
namespace SFTDimension.WeightedPerronComparison
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open PerronInitialShear StableFactorInverse RankFreePerronShear RankFreePerronMinor
open RankFreePolynomialShear RankFreePerronLift AsymmetricGridRounding WeightFilteredAlgebra
open WeightedPerronLift PerronInitialCorrection
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem replaceRow_filtered (weights : Fin d→Nat) {F : M K d} (o : Fin d)
    (fa : WA weights F) : WA weights (replaceRow F o (basis o)) := by
  intro i j n hn
  by_cases ho : i=o
  · subst i
    have ne : o≠j := by intro e; subst j; omega
    simp [replaceRow,basis,ne]
  · rw [replaceRow,if_neg ho]; exact fa i j n hn

theorem replaceRow_deep {F : M K d} (o : Fin d) (df : DeepMatrix 1 F) :
    DeepMatrix 1 (replaceRow F o (basis o)) := by
  intro i j n hn
  by_cases ho : i=o
  · subst i; simp [replaceRow,basis]
    split <;> rfl
  · rw [replaceRow,if_neg ho]; exact df i j n hn

theorem scaled_filtered {F : M K d} (weights : Fin d→Nat) (c : K)
    (f : WA weights F) : WA weights (scaled c F) := by
  intro i j n hn
  unfold scaled
  rw [f i j n hn,zero_mul]

/-- The uniform scalar bounds are chosen before the rank, the filtration
weights and the common cutoff. No integral or positive factorization is
claimed here. -/
theorem align_weighted (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat→K} (factor : StableFactorization r.val f)
    {B M a : K} (Bp : 0≤B) (Mp : 0≤M) (ap : 0<a) :
    ∃ C : K, 0≤C ∧ ∀ (d h : Nat) (o : Fin (d+1)) (weights : Fin (d+1)→Nat)
      (F X : AnalyticMatrix.M K (d+1)) (V W AF AX : Fin (d+1)→Fin (d+1)→K),
      0<h → Polynomial F → Polynomial X → DeepMatrix 1 F → DeepMatrix 1 X →
      det F=normalized ρ f → det X=normalized ρ f →
      MatrixEval ρ F V → MatrixEval ρ X W →
      MatrixEval ρ (adjugate F) AF → MatrixEval ρ (adjugate X) AX →
      a≤magnitude (AF o o) → a≤magnitude (AX o o) →
      WA weights F → WA weights X →
      NormBound r.val B F → NormBound r.val B X →
      NormBound r.val M (adjugate F) → NormBound r.val M (adjugate X) →
      NormBound r.val M (adjugate (replaceRow F o (basis o))) →
      NormBound r.val M (adjugate (replaceRow X o (basis o))) →
      ∀ e : K, 0≤e → WM (fun _=>0) weights h (sub X F) → NormBound r.val e (sub X F) →
      ∃ (w v : Fin (d+1)→K) (L R : Unit K (d+1) r),
       w o=1 ∧ v o=1 ∧ PerronDivision.rowMul w V=(fun _=>0) ∧ PerronDivision.rowMul v W=(fun _=>0) ∧
       (∀ z,PerronDivision.rowMul z V=(fun _=>0)→∃ k : K,z=(fun j=>k*w j)) ∧
       (∀ z,PerronDivision.rowMul z W=(fun _=>0)→∃ k : K,z=(fun j=>k*v j)) ∧
       DeepSL h L ∧ DeepSL h R ∧ compose F R.f=compose L.f X ∧
       (∃ P Q,MatrixEval ρ L.f P ∧ MatrixEval ρ L.g Q ∧
        PerronDivision.rowMul w P=v ∧ PerronDivision.rowMul v Q=w) ∧
       Polynomial L.f ∧ Polynomial L.g ∧
       NormBound r.val (C*e) (sub L.f I) ∧ NormBound r.val (C*e) (sub L.g I) ∧
       NormBound r.val (C*e) (sub R.f I) ∧ NormBound r.val (C*e) (sub R.g I) ∧
       WM (fun _=>0) weights h (sub L.f I) ∧ WM (fun _=>0) weights h (sub L.g I) ∧
       WM (fun _=>0) weights h (sub R.f I) ∧ WM (fun _=>0) weights h (sub R.g I) := by
  have ρp : 0≤ρ := by grind
  have ρr : ρ≤r.val := by grind
  have root := normalized_root factor hp
  have invp : 0<a⁻¹ := Field.IsOrdered.inv_pos_iff.mpr ap
  let m := M*a⁻¹
  have mp : 0≤m := OrderedRing.mul_nonneg Mp (by grind)
  let S := m*m
  have Sp : 0≤S := OrderedRing.mul_nonneg mp mp
  obtain ⟨D,Dp,U⟩ := lift_root_rank_free arch hp hr factor
  let Z := D*(M*(S*B+1))
  have Zu : 0≤S*B+1 := by have := OrderedRing.mul_nonneg Sp Bp; grind
  have Zp : 0≤Z := OrderedRing.mul_nonneg Dp (OrderedRing.mul_nonneg Mp Zu)
  let C := S+Z
  refine ⟨C,by unfold C; grind,?_⟩
  intro d h o weights F X V W AF AX hh pf px df dx dt tx fv xv af ax aden xden fa xa Fb Xb afb axb gfb gxb e ep late eb
  obtain ⟨JF,w,FD,wb,_je,_jb⟩ := minor_polynomial_data o ρp ρr pf df (dt ▸ root) fv af ap Mp Mp aden afb gfb
  obtain ⟨JX,v,xd,_vb,je,jb⟩ := minor_polynomial_data o ρp ρr px dx (tx ▸ root) xv ax ap Mp Mp xden axb gxb
  have ws := span_from_minor o V JF w FD.normal FD.null FD.inv
  have vs := span_from_minor o W JX v xd.normal xd.null xd.inv
  let H := scaled (AX o o)⁻¹ (adjugate (replaceRow X o (basis o)))
  have ha : WA weights H := scaled_filtered weights _ (WA.adjugate (replaceRow_deep o dx) (replaceRow_filtered weights o xa))
  obtain ⟨L,ld,⟨P,Q,pe,qe,le,ge⟩,lf,lg,lfw,lgw⟩ :=
    left_polynomial_correction o F X H V W JX w v FD.normal FD.null xd fv xv je weights late ha mp mp ep wb jb eb
  have eq : m*e*m=S*e := by unfold S; grind
  rw [eq] at lf lg
  obtain ⟨R,rd,re,rfEq,rgEq,rf,rg⟩ := U d h F X V W w v hh pf px df dx dt tx fv xv ws vs
    FD.null xd.null late.delayed L P Q ld pe qe ⟨1,by rw [le]; funext j; grind⟩
    ⟨1,by rw [ge]; funext j; grind⟩
  have weighted := lift_weighted_delay (normalized_constant factor hp) fa xa late lfw lgw rfEq rgEq
  have rev : NormBound r.val e (sub F X) := by
    rw [show sub F X=neg (sub X F) by
      funext i j n; unfold sub add neg; grind]
    exact norm_neg eb
  have E : 0≤(S*B+1)*e := OrderedRing.mul_nonneg Zu ep
  have nf : NormBound r.val (M*((S*B+1)*e)) (compose (adjugate F) (sub (compose L.f X) F)) := by
    rw [numerator_decomposition]
    apply norm_mul r.property E afb
    apply norm_mono (norm_add r.property (norm_mul r.property Bp lf Xb) eb)
    change S*e*B+e≤(S*B+1)*e
    grind
  have ng : NormBound r.val (M*((S*B+1)*e)) (compose (adjugate X) (sub (compose L.g F) X)) := by
    rw [numerator_decomposition]
    apply norm_mul r.property E axb
    apply norm_mono (norm_add r.property (norm_mul r.property Bp lg Fb) rev)
    change S*e*B+e≤(S*B+1)*e
    grind
  have fn := rf _ (OrderedRing.mul_nonneg Mp E) nf
  have gn := rg _ (OrderedRing.mul_nonneg Mp E) ng
  have eq : D*(M*((S*B+1)*e))=Z*e := by unfold Z; grind
  rw [eq] at fn gn
  have sC : S*e≤C*e := OrderedRing.mul_le_mul_of_nonneg_right (by unfold C; grind) ep
  have zC : Z*e≤C*e := OrderedRing.mul_le_mul_of_nonneg_right (by unfold C; grind) ep
  exact ⟨w,v,L,R,FD.normal,xd.normal,FD.null,xd.null,ws,vs,ld,rd,re,⟨P,Q,pe,qe,le,ge⟩,
    eval_polynomial pe,eval_polynomial qe,norm_mono lf sC,norm_mono lg sC,norm_mono fn zC,norm_mono gn zC,
    lfw,lgw,weighted.1,weighted.2⟩

#print axioms align_weighted
end SFTDimension.WeightedPerronComparison

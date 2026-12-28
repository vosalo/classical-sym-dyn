import SFTDimension.RankFreePerronDivision

/-! The finite Perron evaluation implies actual cancellation of the
numerator in the formal matrix lift (not just numerical closeness). -/
namespace SFTDimension.RankFreePerronLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant PerronLift
open SeriesAdjugate PolynomialEval AnalyticSpareBounds StableFactorInverse PerronRootLift
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {ρ : K}


variable {r : {x : K // 0≤x}}
theorem lift_root_rank_free (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (d h : Nat) (F X : M K (d+1))
      (V W : Fin (d+1) → Fin (d+1) → K) (w v : Fin (d+1) → K),
      0<h → Polynomial F → Polynomial X →
      DeepMatrix 1 F → DeepMatrix 1 X →
      det F=normalized ρ f → det X=normalized ρ f →
      MatrixEval ρ F V → MatrixEval ρ X W →
      (∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ c : K,z=(fun j=>c*w j)) →
      (∀ z, PerronDivision.rowMul z W=(fun _=>0) → ∃ c : K,z=(fun j=>c*v j)) →
      PerronDivision.rowMul w V=(fun _=>0) → PerronDivision.rowMul v W=(fun _=>0) →
      AnalyticMatrix.Delayed h (sub X F) →
      ∀ (L : Unit K (d+1) r) (U T : Fin (d+1) → Fin (d+1) → K),
        DeepSL h L → MatrixEval ρ L.f U → MatrixEval ρ L.g T →
        (∃ c : K, PerronDivision.rowMul w U=(fun j=>c*v j)) →
        (∃ c : K, PerronDivision.rowMul v T=(fun j=>c*w j)) →
        ∃ R : Unit K (d+1) r, DeepSL h R ∧
          compose F R.f=compose L.f X ∧
          smul (normalized ρ f) (sub R.f I)=compose (adjugate F) (sub (compose L.f X) F) ∧
          smul (normalized ρ f) (sub R.g I)=compose (adjugate X) (sub (compose L.g F) X) ∧
          (∀ b, 0≤b → NormBound r.val b (compose (adjugate F) (sub (compose L.f X) F)) →
             NormBound r.val (C*b) (sub R.f I)) ∧
          (∀ b, 0≤b → NormBound r.val b (compose (adjugate X) (sub (compose L.g F) X)) →
             NormBound r.val (C*b) (sub R.g I)) := by
  obtain ⟨C,cp,H⟩ := root_quotient_rank_free arch hp hr factor
  refine ⟨C,cp,?_⟩
  intro d h F X V W w v hh pf px df dx ep eq fv xv sf sx wv vw dl L U T hl lv tv uv tw
  have p0 := normalized_constant factor hp
  have prF : Eval ρ (det F) 0 := ep ▸ normalized_root factor hp
  have prX : Eval ρ (det X) 0 := eq ▸ normalized_root factor hp
  obtain ⟨A,ae⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite pf)
  obtain ⟨B,be⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite px)
  have froot := numerator_zero df prF fv xv lv ae sf uv vw
  have xroot := numerator_zero dx prX xv fv tv be sx tw wv
  have dl' : AnalyticMatrix.Delayed h (sub F X) := by
    intro i j k hk
    have e := dl i j k hk
    unfold sub add neg at *
    grind
  have fd := numerator_delay hl.1 dl
  have xd := numerator_delay (deep_inverse L hl.1) dl'
  obtain ⟨Z,ze,zd,zn⟩ := H (d+1) h _ hh froot fd
  obtain ⟨Y,ye,yd,yn⟩ := H (d+1) h _ hh xroot xd
  obtain ⟨b,bp,bf⟩ := polynomial_bound F r.val r.property pf
  obtain ⟨c,cp',cx⟩ := polynomial_bound X r.val r.property px
  obtain ⟨a,ap,fa⟩ := polynomial_bound (adjugate F) r.val r.property (adjugate_finite pf)
  obtain ⟨j,jp,xa⟩ := polynomial_bound (adjugate X) r.val r.property (adjugate_finite px)
  obtain ⟨l,lp,lf,lg⟩ := L.bounded
  have nf := norm_mul r.property (show 0≤l*c+b by have := OrderedRing.mul_nonneg lp cp'; grind) fa
    (norm_sub r.property (norm_mul r.property cp' lf cx) bf)
  have nx := norm_mul r.property (show 0≤l*b+c by have := OrderedRing.mul_nonneg lp bp; grind) xa
    (norm_sub r.property (norm_mul r.property bp lg bf) cx)
  have bn : 0≤a*(l*c+b) := OrderedRing.mul_nonneg ap (by have := OrderedRing.mul_nonneg lp cp'; grind)
  have cn : 0≤j*(l*b+c) := OrderedRing.mul_nonneg jp (by have := OrderedRing.mul_nonneg lp bp; grind)
  have fadj : compose F (adjugate F)=smul (normalized ρ f) I := ep ▸ adjugate_left F
  have adjf : compose (adjugate F) F=smul (normalized ρ f) I := ep ▸ adjugate_right df
  have xadj : compose X (adjugate X)=smul (normalized ρ f) I := eq ▸ adjugate_left X
  have adjx : compose (adjugate X) X=smul (normalized ρ f) I := eq ▸ adjugate_right dx
  obtain ⟨R,rf,rg,rel,sl,invdeep⟩ := lift_unit p0 fadj adjf xadj adjx L ze ye
    (OrderedRing.mul_nonneg cp bn) (OrderedRing.mul_nonneg cp cn) (zn _ bn nf) (yn _ cn nx)
    df ep eq hh hl zd yd
  have e : sub R.f I=Z := by rw [rf]; funext i j k; unfold sub add neg; grind
  have t : sub R.g I=Y := by rw [rg]; funext i j k; unfold sub add neg; grind
  refine ⟨R,sl,rel,e ▸ ze,t ▸ ye,?_,?_⟩
  · rw [e]; exact zn
  · rw [t]; exact yn


theorem quotient_difference_rank_free (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (d h : Nat) (N Q Z Y : M K d) (e : K), 0<h → 0≤e →
      MatrixEval ρ N (fun _ _=>0) → MatrixEval ρ Q (fun _ _=>0) →
      AnalyticMatrix.Delayed h N → AnalyticMatrix.Delayed h Q →
      smul (normalized ρ f) Z=N → smul (normalized ρ f) Y=Q →
      NormBound r.val e (sub N Q) → NormBound r.val (C*e) (sub Z Y) := by
  obtain ⟨C,cp,H⟩ := root_quotient_rank_free arch hp hr factor
  refine ⟨C,cp,?_⟩
  intro d h N Q Z Y e hh ep nr qr nd qd ze ye bound
  have eval := nr.sub qr
  have e0 : (fun _ _ : Fin d => (0:K)-0)=(fun _ _=>0) := by funext i j; grind
  rw [e0] at eval
  have late : AnalyticMatrix.Delayed h (sub N Q) := by
    intro i j k hk
    unfold sub add neg
    rw [nd i j k hk,qd i j k hk]; grind
  obtain ⟨A,ae,ad,ab⟩ := H d h _ hh eval late
  have eq : smul (normalized ρ f) (sub Z Y)=smul (normalized ρ f) A := by
    rw [smul_sub,ze,ye,ae]
  rw [smul_cancel (normalized_constant factor hp) eq]
  exact ab e ep bound

theorem lift_lipschitz_rank_free (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (d h : Nat) (F X L T R S : M K d) (a b e : K),
      0<h → 0≤a → 0≤b → 0≤e →
      MatrixEval ρ (numerator F X L) (fun _ _=>0) →
      MatrixEval ρ (numerator F X T) (fun _ _=>0) →
      AnalyticMatrix.Delayed h (numerator F X L) →
      AnalyticMatrix.Delayed h (numerator F X T) →
      smul (normalized ρ f) (sub R I)=numerator F X L →
      smul (normalized ρ f) (sub S I)=numerator F X T →
      NormBound r.val a (adjugate F) → NormBound r.val b X →
      NormBound r.val e (sub L T) → NormBound r.val (C*(a*(e*b))) (sub R S) := by
  obtain ⟨C,cp,H⟩ := quotient_difference_rank_free arch hp hr factor
  refine ⟨C,cp,?_⟩
  intro d h F X L T R S a b e hh ap bp ep le te ld td re se ab xb eb
  have nbd : NormBound r.val (a*(e*b)) (sub (numerator F X L) (numerator F X T)) := by
    rw [numerator_diff]
    exact norm_mul r.property (OrderedRing.mul_nonneg ep bp) ab (norm_mul r.property bp eb xb)
  have bd := H d h _ _ _ _ _ hh (OrderedRing.mul_nonneg ap (OrderedRing.mul_nonneg ep bp))
    le te ld td re se nbd
  have eq : sub (sub R I) (sub S I)=sub R S := by
    funext i j n; unfold sub add neg; grind
  rwa [eq] at bd

#print axioms lift_root_rank_free
#print axioms lift_lipschitz_rank_free
end SFTDimension.RankFreePerronLift

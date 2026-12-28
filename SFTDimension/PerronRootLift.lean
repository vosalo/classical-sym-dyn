import SFTDimension.SeriesAdjugate
import SFTDimension.PolynomialEval

/-! The finite Perron evaluation implies actual cancellation of the
numerator in the formal matrix lift (not just numerical closeness). -/
namespace SFTDimension.PerronRootLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant PerronLift
open SeriesAdjugate PolynomialEval AnalyticSpareBounds StableFactorInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] {d : Nat} {ρ : K}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem matrix_eval_exists {F : M K d} (pf : Polynomial F) :
    ∃ V, MatrixEval ρ F V := by
  obtain ⟨N,hN⟩ := pf
  have E i j := Eval.exists_of_finite ρ (F i j) ⟨N,hN i j⟩
  exact ⟨fun i j=>Classical.choose (E i j),fun i j=>Classical.choose_spec (E i j)⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem smul_eval {p : Nat → K} {A : M K d} {c : K} {V : Fin d → Fin d → K}
    (hp : Eval ρ p c) (hV : MatrixEval ρ A V) :
    MatrixEval ρ (smul p A) (fun i j => V i j*c) :=
  fun i j => (hV i j).mul hp

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem adjugate_null {F : M K d} {V B : Fin d → Fin d → K}
    (df : DeepMatrix 1 F) (hp : Eval ρ (det F) 0)
    (fv : MatrixEval ρ F V) (av : MatrixEval ρ (adjugate F) B) :
    matMul B V=fun _ _=>0 := by
  have e := av.mul fv
  rw [adjugate_right df] at e
  have z := smul_eval hp (MatrixEval.ident (K:=K) (ρ:=ρ) d)
  have g : (fun i j : Fin d => (if i=j then (1:K) else 0)*0)=fun _ _=>0 := by
    funext i j; rw [mul_zero]
  rw [g] at z
  exact e.unique z

/-- The row-span condition is the precise one-dimensional Perron
kernel hypothesis. It is only imposed on the left nullspace at ρ. -/
theorem numerator_zero {F X L : M K d}
    {V W U B : Fin d → Fin d → K} {w v : Fin d → K}
    (df : DeepMatrix 1 F) (hp : Eval ρ (det F) 0)
    (fv : MatrixEval ρ F V) (xv : MatrixEval ρ X W)
    (lv : MatrixEval ρ L U) (av : MatrixEval ρ (adjugate F) B)
    (span : ∀ z : Fin d → K, PerronDivision.rowMul z V=(fun _=>0) →
      ∃ c : K, z=(fun j=>c*w j))
    (uv : ∃ c : K, PerronDivision.rowMul w U=(fun j=>c*v j))
    (vw : PerronDivision.rowMul v W=(fun _=>0)) :
    MatrixEval ρ (compose (adjugate F) (sub (compose L X) F)) (fun _ _=>0) := by
  have null := adjugate_null df hp fv av
  have ev := av.mul ((lv.mul xv).sub fv)
  have ez : matMul B (fun i j=>matMul U W i j-V i j)=fun _ _=>0 := by
    funext i j
    have r : PerronDivision.rowMul (B i) V=(fun _=>0) := congrFun null i
    obtain ⟨a,ha⟩ := span _ r
    obtain ⟨c,hc⟩ := uv
    change PerronDivision.rowMul (B i) (fun i j=>PerronDivision.matMul U W i j-V i j) j=0
    have q : PerronDivision.rowMul (B i) (PerronDivision.matMul U W)=(fun _=>0) := by
      rw [←PerronDivision.row_assoc,ha,PerronDivision.row_scale,hc]
      have h := PerronDivision.row_scale (d:=d) a (fun k=>c*v k) W
      rw [h,PerronDivision.row_scale,vw]
      funext k; grind
    have u : (fun i j=>PerronDivision.matMul U W i j-V i j) =
        (fun i j=>PerronDivision.matMul U W i j+(-V i j)) := by funext i j; grind
    rw [u,PerronDivision.row_addMat,q]
    have hn : PerronDivision.rowMul (B i) (fun i j=>-V i j)=(fun _=>0) := by
      funext j
      unfold PerronDivision.rowMul
      have e : sum d (fun k => B i k * -V k j)=
          -sum d (fun k => B i k*V k j) := by
        rw [show -sum d (fun k => B i k*V k j)=sum d (fun k=>B i k*V k j)*(-1) by grind,←sum_mul_scalar]
        apply congrArg (sum d); funext k; grind
      rw [e]
      change -PerronDivision.rowMul (B i) V j=0
      rw [r]; grind
    rw [hn]; grind
  rwa [ez] at ev


variable {r : {x : K // 0≤x}}

theorem root_quotient_uniform (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) (d : Nat) :
    ∃ C : K, 0≤C ∧ ∀ (h : Nat) (N : M K d), 0<h →
      MatrixEval ρ N (fun _ _=>0) → AnalyticMatrix.Delayed h N →
      ∃ Z : M K d, smul (normalized ρ f) Z=N ∧ AnalyticMatrix.Delayed h Z ∧
        ∀ b, 0≤b → NormBound r.val b N → NormBound r.val (C*b) Z := by
  obtain ⟨C,cp,H⟩ := matrix_quotient_uniform (d:=d) arch hp hr factor
  refine ⟨C,cp,fun h N hh ev dl=> ?_⟩
  let P i j := Classical.choose (ev i j)
  have pe : fromLists P=N := by
    funext i j
    exact (Classical.choose_spec (ev i j)).1
  obtain ⟨Z,eq,de,nb⟩ := H h P hh (fun i j=>(Classical.choose_spec (ev i j)).2)
    (by rwa [pe])
  rw [pe] at eq nb
  exact ⟨Z,eq,de,nb⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem numerator_decomposition (F X L : M K d) :
    sub (compose L X) F = add (compose (sub L I) X) (sub X F) := by
  rw [mul_sub_left,left_id]
  funext i j n
  unfold sub add neg
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem numerator_delay {F X L : M K d} {h : Nat}
    (dl : DeepMatrix h L) (dx : AnalyticMatrix.Delayed h (sub X F)) :
    AnalyticMatrix.Delayed h (compose (adjugate F) (sub (compose L X) F)) := by
  rw [numerator_decomposition]
  have z : AnalyticMatrix.Delayed 0 (adjugate F) := by intro i j k hk; omega
  have x : AnalyticMatrix.Delayed 0 X := by intro i j k hk; omega
  have e := delayed_product (deep_dev dl) x
  rw [Nat.add_zero] at e
  have q := delayed_product z (delayed_add e dx)
  rwa [Nat.zero_add] at q


theorem polynomial_bound (F : M K d) (r : K) (rp : 0≤r) (pf : Polynomial F) :
    ∃ B,0≤B ∧ NormBound r B F := by
  obtain ⟨N,hn⟩ := pf
  let P i j := polyList (F i j) N
  have eq i j : PerronDivision.coeff (P i j)=F i j := coeff_polyList_exact _ N (hn i j)
  let a i := sum d (fun j=>PerronDivision.norm r (P i j))
  let B := sum d a
  have an i : 0≤a i := by
    unfold a
    have e := sum_mono (f:=fun _ : Fin d=>(0:K)) (g:=fun j=>PerronDivision.norm r (P i j))
      (fun j=>PerronDivision.norm_nonneg rp (P i j))
    rwa [sum_zero _ (fun _=>rfl)] at e
  have bp : 0≤B := by
    unfold B
    have e := sum_mono (f:=fun _ : Fin d=>(0:K)) (g:=a) an
    rwa [sum_zero _ (fun _=>rfl)] at e
  refine ⟨B,bp,fun n i=>?_⟩
  have row : sum d (fun j=>mass r (F i j) n)≤a i := by
    apply sum_mono
    intro j
    rw [←eq i j]
    exact PerronDivision.mass_coeff r rp (P i j) n
  have t := sum_mono (f:=fun k : Fin d=>if k=i then a i else 0) (g:=a)
    (fun k=>by dsimp only; by_cases h : k=i
               · subst k; rw [if_pos rfl]; exact IsPreorder.le_refl _
               · rw [if_neg h]; exact an k)
  rw [sum_pick] at t
  exact IsPreorder.le_trans _ _ _ row t


/-- The right lift is a genuine bounded series unit whenever the
polynomial left unit transports the Perron left nullspaces in both
directions. The norm control constant is chosen before the delay,
presentations, or left unit. -/
theorem lift_root_uniform (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) (d : Nat) :
    ∃ C : K, 0≤C ∧ ∀ (h : Nat) (F X : M K (d+1))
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
  obtain ⟨C,cp,H⟩ := root_quotient_uniform arch hp hr factor (d+1)
  refine ⟨C,cp,?_⟩
  intro h F X V W w v hh pf px df dx ep eq fv xv sf sx wv vw dl L U T hl lv tv uv tw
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
  obtain ⟨Z,ze,zd,zn⟩ := H h _ hh froot fd
  obtain ⟨Y,ye,yd,yn⟩ := H h _ hh xroot xd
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


/-- The normalized null row spans the left nullspace if the padded
deleted minor admits a right inverse on the other rows. -/
theorem span_from_minor (o : Fin d) (V J : Fin d → Fin d → K) (w : Fin d → K)
    (wo : w o=1) (wv : PerronDivision.rowMul w V=(fun _=>0))
    (inv : ∀ i j, i≠o → PerronDivision.matMul V J i j = if i=j then 1 else 0) :
    ∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ c : K,z=(fun j=>c*w j) := by
  intro z zv
  let u := fun j=>z j-z o*w j
  have uo : u o=0 := by unfold u; rw [wo]; grind
  have uv : PerronDivision.rowMul u V=(fun _=>0) := by
    unfold u
    rw [PerronDivision.row_sub,PerronDivision.row_scale,zv,wv]
    funext j; grind
  have e := PerronDivision.minor_inverse_effect o u V J uo inv
  rw [uv] at e
  have zero : PerronDivision.rowMul (fun _ : Fin d=>(0:K)) J=fun _=>0 := by
    funext j
    apply sum_zero
    intro k; rw [zero_mul]
  rw [zero] at e
  refine ⟨z o,?_⟩
  funext j
  have hj := congrFun e j
  unfold u at hj
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem smul_sub (p : Nat → K) (A B : M K d) :
    smul p (sub A B)=sub (smul p A) (smul p B) := by
  funext i j n
  unfold smul sub add neg
  rw [left_add,left_neg]


/-- The uniform division estimate applies also to differences of
numerators, by uniqueness of the scalar-cancelled quotient. -/
theorem quotient_difference (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) (d : Nat) :
    ∃ C : K, 0≤C ∧ ∀ (h : Nat) (N Q Z Y : M K d) (e : K), 0<h → 0≤e →
      MatrixEval ρ N (fun _ _=>0) → MatrixEval ρ Q (fun _ _=>0) →
      AnalyticMatrix.Delayed h N → AnalyticMatrix.Delayed h Q →
      smul (normalized ρ f) Z=N → smul (normalized ρ f) Y=Q →
      NormBound r.val e (sub N Q) → NormBound r.val (C*e) (sub Z Y) := by
  obtain ⟨C,cp,H⟩ := root_quotient_uniform arch hp hr factor d
  refine ⟨C,cp,?_⟩
  intro h N Q Z Y e hh ep nr qr nd qd ze ye bound
  have eval := nr.sub qr
  have e0 : (fun _ _ : Fin d => (0:K)-0)=(fun _ _=>0) := by funext i j; grind
  rw [e0] at eval
  have late : AnalyticMatrix.Delayed h (sub N Q) := by
    intro i j k hk
    unfold sub add neg
    rw [nd i j k hk,qd i j k hk]; grind
  obtain ⟨A,ae,ad,ab⟩ := H h _ hh eval late
  have eq : smul (normalized ρ f) (sub Z Y)=smul (normalized ρ f) A := by
    rw [smul_sub,ze,ye,ae]
  rw [smul_cancel (normalized_constant factor hp) eq]
  exact ab e ep bound


def numerator (F X L : M K d) : M K d :=
  compose (adjugate F) (sub (compose L X) F)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem numerator_diff (F X L T : M K d) :
    sub (numerator F X L) (numerator F X T) =
      compose (adjugate F) (compose (sub L T) X) := by
  unfold numerator
  rw [←mul_sub_right, mul_sub_left]
  congr 1
  funext i j n
  unfold sub add neg; grind

/-- On a fixed pair of presentations, the right-lift comparison is
Lipschitz in the left operator in weighted mass. The estimates apply
separately to the forward and the inverse operator. -/
theorem lift_lipschitz (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) (d : Nat) :
    ∃ C : K, 0≤C ∧ ∀ (h : Nat) (F X L T R S : M K d) (a b e : K),
      0<h → 0≤a → 0≤b → 0≤e →
      MatrixEval ρ (numerator F X L) (fun _ _=>0) →
      MatrixEval ρ (numerator F X T) (fun _ _=>0) →
      AnalyticMatrix.Delayed h (numerator F X L) →
      AnalyticMatrix.Delayed h (numerator F X T) →
      smul (normalized ρ f) (sub R I)=numerator F X L →
      smul (normalized ρ f) (sub S I)=numerator F X T →
      NormBound r.val a (adjugate F) → NormBound r.val b X →
      NormBound r.val e (sub L T) → NormBound r.val (C*(a*(e*b))) (sub R S) := by
  obtain ⟨C,cp,H⟩ := quotient_difference arch hp hr factor d
  refine ⟨C,cp,?_⟩
  intro h F X L T R S a b e hh ap bp ep le te ld td re se ab xb eb
  have nbd : NormBound r.val (a*(e*b)) (sub (numerator F X L) (numerator F X T)) := by
    rw [numerator_diff]
    exact norm_mul r.property (OrderedRing.mul_nonneg ep bp) ab (norm_mul r.property bp eb xb)
  have bd := H h _ _ _ _ _ hh (OrderedRing.mul_nonneg ap (OrderedRing.mul_nonneg ep bp))
    le te ld td re se nbd
  have eq : sub (sub R I) (sub S I)=sub R S := by
    funext i j n; unfold sub add neg; grind
  rwa [eq] at bd

end SFTDimension.PerronRootLift

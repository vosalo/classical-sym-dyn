import SFTDimension.PerronRootLift
import SFTDimension.AnalyticPathSampling

/-! Uniform continuity of the right-hand Perron lift. The supplied
left path has polynomial evaluations and bounded absolute continuity.
The right path may have infinite series entries. -/
namespace SFTDimension.PerronPathLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open PerronLift PerronRootLift SeriesAdjugate PolynomialEval StableFactorInverse
open IntegralRounding (magnitude)
open AnalyticPathSampling
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def OnInterval (s : K) := 0≤s ∧ s≤1

structure UniformAbs (L : K → Unit K d r) : Prop where
  bounded : ∃ B,0≤B ∧ ∀ s, OnInterval s →
    NormBound r.val B (L s).f ∧ NormBound r.val B (L s).g
  uniform : ∀ e : K, 0<e → ∃ η,0<η ∧ ∀ s t,
    OnInterval s → OnInterval t → magnitude (t-s)≤η →
    NormBound r.val e (sub (L t).f (L s).f) ∧
    NormBound r.val e (sub (L t).g (L s).g)

theorem UniformAbs.relative (arch : Arch K) {L : K → Unit K d r}
    (H : UniformAbs L) (ε : K) (ep : 0<ε) :
    ∃ η,0<η ∧ ∀ s t, OnInterval s → OnInterval t → magnitude (t-s)≤η →
      SymBall ε 1 ((L s)⁻¹*(L t)) := by
  obtain ⟨B,bp,bd⟩ := H.bounded
  obtain ⟨e,he,eb⟩ := arch.small ε ep B bp
  obtain ⟨η,ηp,un⟩ := H.uniform e he
  refine ⟨η,ηp,fun s t hs ht st=>?_⟩
  have v := un s t hs ht st
  have sym : magnitude (s-t)≤η := by
    rw [show s-t= -(t-s) by grind,SeriesInverse.mag_neg]; exact st
  have w := un t s ht hs sym
  change NormBound r.val (rad ε 1) (sub (compose (L s).g (L t).f) I) ∧
    NormBound r.val (rad ε 1) (sub (compose (L t).g (L s).f) I)
  rw [show rad ε 1=ε by unfold rad; rw [pow_succ,pow_zero,one_mul]; grind]
  have f : sub (compose (L s).g (L t).f) I=
      compose (L s).g (sub (L t).f (L s).f) := by
    rw [mul_sub_right,(L s).left]
  have g : sub (compose (L t).g (L s).f) I=
      compose (L t).g (sub (L s).f (L t).f) := by
    rw [mul_sub_right,(L t).left]
  rw [f,g]
  exact ⟨norm_mono (norm_mul r.property (by grind) (bd s hs).2 v.1) eb,
    norm_mono (norm_mul r.property (by grind) (bd t ht).2 w.1) eb⟩


structure LiftAt (F : M K (d+1)) (p : Nat → K) (h : Nat)
    (C : K) (L R : Unit K (d+1) r) : Prop where
  deep : DeepSL h R
  compare : compose F R.f=compose L.f F
  forwardEq : smul p (sub R.f I)=numerator F F L.f
  backwardEq : smul p (sub R.g I)=numerator F F L.g
  forwardBound : ∀ b, 0≤b → NormBound r.val b (numerator F F L.f) →
    NormBound r.val (C*b) (sub R.f I)
  backwardBound : ∀ b, 0≤b → NormBound r.val b (numerator F F L.g) →
    NormBound r.val (C*b) (sub R.g I)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem same_numerator (F L : M K d) :
    numerator F F L=compose (adjugate F) (compose (sub L I) F) := by
  unfold numerator
  rw [mul_sub_left,left_id]

/-- On one presentation, an actual bounded continuous right path can
be lifted from a polynomial left path preserving its Perron null ray
in both directions. The choices use no completeness assumption. -/
theorem lift_path (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (V : Fin (d+1) → Fin (d+1) → K)
    (w : Fin (d+1) → K) (hh : 0<h)
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F V)
    (sp : ∀ z, PerronDivision.rowMul z V=(fun _=>0) → ∃ c : K,z=(fun j=>c*w j))
    (wv : PerronDivision.rowMul w V=(fun _=>0))
    (L : K → Unit K (d+1) r) (un : UniformAbs L)
    (eligible : ∀ s, OnInterval s → DeepSL h (L s) ∧
      ∃ U T, MatrixEval ρ (L s).f U ∧ MatrixEval ρ (L s).g T ∧
        (∃ c : K,PerronDivision.rowMul w U=(fun j=>c*w j)) ∧
        (∃ c : K,PerronDivision.rowMul w T=(fun j=>c*w j))) :
    ∃ R : K → Unit K (d+1) r, UniformAbs R ∧ ∀ s, OnInterval s →
      DeepSL h (R s) ∧ compose F (R s).f=compose (L s).f F := by
  classical
  obtain ⟨C,cp,H⟩ := lift_root_uniform arch hp hr factor d
  obtain ⟨D,dp,J⟩ := lift_lipschitz arch hp hr factor (d+1)
  have late : AnalyticMatrix.Delayed h (sub F F) := by rw [sub_self]; exact fun _ _ _ _=>rfl
  have E s (hs : OnInterval s) : ∃ R, LiftAt F (normalized ρ f) h C (L s) R := by
    obtain ⟨ld,U,T,le,te,lu,lt⟩ := eligible s hs
    obtain ⟨R,rd,re,r1,r2,b1,b2⟩ := H h F F V V w w hh pf pf df df dt dt fv fv
      sp sp wv wv late (L s) U T ld le te lu lt
    exact ⟨R,rd,re,r1,r2,b1,b2⟩
  let R (s : K) : Unit K (d+1) r :=
    if hs : OnInterval s then Classical.choose (E s hs) else 1
  have Rgood s (hs : OnInterval s) : LiftAt F (normalized ρ f) h C (L s) (R s) := by
    unfold R; rw [dif_pos hs]; exact Classical.choose_spec (E s hs)
  obtain ⟨A,ap,ab⟩ := polynomial_bound (adjugate F) r.val r.property (adjugate_finite pf)
  obtain ⟨B,bp,fb⟩ := polynomial_bound F r.val r.property pf
  obtain ⟨E0,ep,eb⟩ := un.bounded
  let M := A*((E0+1)*B)
  have mp : 0≤M := OrderedRing.mul_nonneg ap (OrderedRing.mul_nonneg (by grind) bp)
  have nn (T : AnalyticMatrix.M K (d+1)) (tb : NormBound r.val E0 T) : NormBound r.val M (numerator F F T) := by
    rw [same_numerator]
    exact norm_mul r.property (OrderedRing.mul_nonneg (by grind) bp) ab
      (norm_mul r.property bp (norm_sub r.property tb (norm_I _)) fb)
  refine ⟨R,⟨?_,?_⟩,fun s hs=>⟨(Rgood s hs).deep,(Rgood s hs).compare⟩⟩
  · refine ⟨1+C*M,by have := OrderedRing.mul_nonneg cp mp; grind,fun s hs=>?_⟩
    have q := Rgood s hs
    have fbnd := q.forwardBound _ mp (nn _ (eb s hs).1)
    have gbnd := q.backwardBound _ mp (nn _ (eb s hs).2)
    rw [←add_sub I (R s).f,←add_sub I (R s).g]
    exact ⟨norm_add r.property (norm_I _) fbnd,norm_add r.property (norm_I _) gbnd⟩
  · intro ε εp
    obtain ⟨e,he,ec⟩ := arch.small ε εp (D*(A*B)) (OrderedRing.mul_nonneg dp (OrderedRing.mul_nonneg ap bp))
    obtain ⟨η,ηp,adj⟩ := un.uniform e he
    refine ⟨η,ηp,fun s t hs ht st=>?_⟩
    have raw := adj s t hs ht st
    obtain ⟨A0,ae⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite pf)
    have root : Eval ρ (det F) 0 := dt ▸ normalized_root factor hp
    have good s (hs : OnInterval s) :=
      eligible s hs
    have prop s (hs : OnInterval s) :
      MatrixEval ρ (numerator F F (L s).f) (fun _ _=>0) ∧
      MatrixEval ρ (numerator F F (L s).g) (fun _ _=>0) ∧
      AnalyticMatrix.Delayed h (numerator F F (L s).f) ∧
      AnalyticMatrix.Delayed h (numerator F F (L s).g) := by
      obtain ⟨ld,U,T,le,te,lu,lt⟩ := good s hs
      exact ⟨numerator_zero df root fv fv le ae sp lu wv,
        numerator_zero df root fv fv te ae sp lt wv,
        numerator_delay ld.1 late,numerator_delay (deep_inverse _ ld.1) late⟩
    obtain ⟨sf,sg,sfd,sgd⟩ := prop s hs
    obtain ⟨tf,tg,tfd,tgd⟩ := prop t ht
    have q := J h F F (L t).f (L s).f (R t).f (R s).f A B e hh ap bp (by grind)
      tf sf tfd sfd (Rgood t ht).forwardEq (Rgood s hs).forwardEq ab fb raw.1
    have u := J h F F (L t).g (L s).g (R t).g (R s).g A B e hh ap bp (by grind)
      tg sg tgd sgd (Rgood t ht).backwardEq (Rgood s hs).backwardEq ab fb raw.2
    exact ⟨norm_mono q (by grind),norm_mono u (by grind)⟩


theorem UniformAbs.inverse {L : K → Unit K d r} (H : UniformAbs L) :
    UniformAbs (fun s => (L s)⁻¹) := by
  constructor
  · obtain ⟨B,bp,bd⟩ := H.bounded
    exact ⟨B,bp,fun s hs=>⟨(bd s hs).2,(bd s hs).1⟩⟩
  · intro e ep
    obtain ⟨η,ηp,u⟩ := H.uniform e ep
    exact ⟨η,ηp,fun s t hs ht st=>⟨(u s t hs ht st).2,(u s t hs ht st).1⟩⟩

/-- Tracking uses inverse multiplier paths. This packages absolute
uniform continuity, the depth, and the known integral endpoint. -/
def inversePath (arch : Arch K) (hh : 0<h)
    (R : K → Unit K (d+1) r) (un : UniformAbs R)
    (start : R 0=1)
    (deep : ∀ s, OnInterval s → DeepSL h (R s))
    (last : GridSL h (R 1)) : UniformDeepPath d h r where
  value s := (R s)⁻¹
  start := by rw [start]; rfl
  deep s lo hi := deepSL_inv hh (deep s ⟨lo,hi⟩)
  grid := gridSL_inv hh last
  uniform ε ep := by
    obtain ⟨η,ηp,ue⟩ := un.inverse.relative arch ε ep
    exact ⟨η,ηp,fun s t ls hs lt ht st=>ue s t ⟨ls,hs⟩ ⟨lt,ht⟩ st⟩

/-- A supplied endpoint lift is the exact endpoint of every lifted
path, since F has identity constant term. This also handles the
initial endpoint, by using J=1. -/
theorem lift_endpoint {F : M K d} (df : DeepMatrix 1 F)
    {L R J : Unit K d r} (re : compose F R.f=compose L.f F)
    (je : compose F J.f=compose L.f F) : R=J :=
  AnalyticMatrix.Unit.ext (cancel_formal df (re.trans je.symm))

end SFTDimension.PerronPathLift

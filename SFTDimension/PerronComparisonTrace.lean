import SFTDimension.PerronComparisonPath
import SFTDimension.PerronEndpointTrace
import SFTDimension.PerronAppendWord

/-! A uniformly buffered exact signed comparison of two nearby
presentations, with no supplied continuous path. The endpoint
congruence certificates remain inputs. -/
namespace SFTDimension.PerronComparisonTrace
open Lean.Grind Semiring Std AnalyticMatrix AnalyticSpare
open SeriesInverse SeriesDeterminant PolynomialEval StableFactorInverse
open PerronRootLift PerronPathLift PerronAppend PerronComparisonPath
open AnalyticJointError AnalyticStableTrack AnalyticPathSampling
open PerronEndpointTrace
open LayerSymbol LayerSymbol.Poly LayerSymbol.Laws
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ : K} {r : {x : K // 0≤x}}
set_option linter.unusedSectionVars false

theorem unappend_poly {F : M K d} (pf : Polynomial (appendSlot F)) :
    Polynomial F := by
  obtain ⟨N,hn⟩ := pf
  refine ⟨N,fun i j n h=>?_⟩
  have v := hn i.castSucc j.castSucc n h
  rwa [appendSlot_cc] at v

theorem unappend_integral {F : M K d} (pf : AllIntegral (appendSlot F)) :
    AllIntegral F := by
  intro i j n
  have v := pf i.castSucc j.castSucc n
  rwa [appendSlot_cc] at v

/-- All analytic scales are fixed from the reference, cofactor, radius
and tolerance before the polynomial comparison and its degree are
provided. A sufficiently close same-determinant input and two exact
eligible endpoint words have a finite signed monomial trace in three
additional identity coordinates. No continuity, path-length, or
polynomial-degree assumption is made. -/
theorem uniform_family_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (a₀ : Nat) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {τ : K} (tp : 0<τ)
    {f : Nat → K} (factor : StableFactorization r.val f)
    {bound den : K} (bp : 0≤bound) (dp : 0<den) (o : Fin (d+1)) :
    ∃ (a b : Nat) (e₀ : K), a₀≤a ∧ a+a≤b ∧ 0<e₀ ∧
      ∀ (F : M K (d+1)) (Z A : Fin (d+1) → Fin (d+1) → K),
      Polynomial F → DeepMatrix 1 F → det F=normalized ρ f →
      MatrixEval ρ F Z → MatrixEval ρ (SeriesAdjugate.adjugate F) A →
      den≤IntegralRounding.magnitude (A o o) → NormBound r.val bound F →
      ∃ (w : Fin (d+1) → K), w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      ∀ (X : M K (d+1))
        (_px : Polynomial X) (_dx : DeepMatrix 1 X)
        (_tx : det X=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub X F))
        (_eb : NormBound r.val e₀ (sub X F))
        (U V : Unit K (d+1) r) (B : Fin (d+1) → Fin (d+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V)
        (_comp : compose F V.f=compose U.f X)
        (_ue : MatrixEval ρ U.f B) (_pos : 0<PerronDivision.rowMul w B o)
        (_tr : Triple (Fin (d+2))) (u v : W (Fin (d+2)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=(appendUnit U)⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=(appendUnit V)⁻¹),
        Trace (stable_matrix (appendSlot X)) (stable_matrix (appendSlot F)) a τ
          (stable (appendUnit U)) (stable (appendUnit V)) := by
  obtain ⟨η,C,c,ηp,η1,Cp,c1,H⟩ :=
    comparison_family_paths arch hp hr (by grind) factor bp dp o
  let half := τ*(1+1:K)⁻¹
  have two : (0:K)<1+1 := by have := OrderedRing.zero_lt_one (R:=K); grind
  have halfp : 0<half := OrderedRing.mul_pos tp (Field.IsOrdered.inv_pos_iff.mpr two)
  have half2 : half+half=τ := by
    unfold half
    have := Field.mul_inv_cancel (show (1+1:K)≠0 by grind)
    grind
  obtain ⟨e,ep,eb⟩ := arch.small half halfp C Cp
  let e₀ := if e≤η then e else η
  have e₀p : 0<e₀ := by unfold e₀; split <;> grind
  have e₀η : e₀≤η := by unfold e₀; split <;> grind
  have e₀e : e₀≤e := by unfold e₀; split <;> grind
  have e₀b : C*e₀≤half := IsPreorder.le_trans _ _ _
    (OrderedRing.mul_le_mul_of_nonneg_left e₀e Cp) eb
  obtain ⟨a,b,ha,ab,T⟩ := uniform_exact_trace (d:=d+1) (r:=r) Fl arch (a₀+1)
    (Preorder.lt_trans hp hr) rl halfp c1
  refine ⟨a,b,e₀,by omega,ab,e₀p,?_⟩
  intro F Z A pf df dt fv af aden Bf
  obtain ⟨w,wo,wv,span,H⟩ := H F Z A pf df dt fv af aden Bf
  refine ⟨w,wo,wv,span,?_⟩
  intro X px dx tx late bound U V B ud vd comp ue pos tr u v hu hv eu ev
  have Udata := endpoint_poly u eu
  have Vdata := endpoint_poly v ev
  have Up : Polynomial U.f := unappend_poly Udata.1
  have Ug : Polynomial U.g := unappend_poly Udata.2.1
  have Vp : Polynomial V.f := unappend_poly Vdata.1
  have hh : 0<b+b := by omega
  obtain ⟨L,R,Lu,Ru,L0,R0,L1,R1,paths⟩ :=
    H (b+b) X e₀ hh (Preorder.le_of_lt e₀p) e₀η px dx tx late bound U V B ud vd Up Ug Vp comp ue pos
  have lg : GridSL (b+b) (L 1) := by
    rw [L1]
    exact ⟨append_deepSL ud,Udata.2.2.1⟩
  have rg : GridSL (b+b) (R 1) := by
    rw [R1]
    exact ⟨append_deepSL vd,Vdata.2.2.1⟩
  let P := inversePath arch hh L Lu L0 (fun s hs=>(paths s hs).1) lg
  let Q := inversePath arch hh R Ru R0 (fun s hs=>(paths s hs).2.1) rg
  have eP : OrderedWordEndpoint.readW r u=P.value 1 := by
    change OrderedWordEndpoint.readW r u=(L 1)⁻¹
    rw [L1,eu]
  have eQ : OrderedWordEndpoint.readW r v=Q.value 1 := by
    change OrderedWordEndpoint.readW r v=(R 1)⁻¹
    rw [R1,ev]
  have t := T P Q tr u v hu hv eP eQ (appendSlot X) (appendSlot F) (C*e₀)
    (OrderedRing.mul_nonneg Cp (Preorder.le_of_lt e₀p))
    (fun s lo hi=>by
      change NormBound r.val c (presentation (appendSlot X) ((L s)⁻¹)⁻¹ ((R s)⁻¹)⁻¹)
      rw [inv_inv,inv_inv]
      exact (paths s ⟨lo,hi⟩).2.2.1)
    (fun s lo hi=>by
      change NormBound r.val (C*e₀) (sub (presentation (appendSlot X) ((L s)⁻¹)⁻¹ ((R s)⁻¹)⁻¹) (appendSlot F))
      rw [inv_inv,inv_inv]
      exact (paths s ⟨lo,hi⟩).2.2.2)
  change Trace (stable_matrix (appendSlot X)) (stable_matrix (appendSlot F)) a (C*e₀+half)
    (stable ((L 1)⁻¹))⁻¹ (stable ((R 1)⁻¹))⁻¹ at t
  rw [stable_inv,stable_inv,inv_inv,inv_inv,L1,R1] at t
  exact Trace.weaken t (by grind)

/-- Fixed reference specialization. -/
theorem uniform_comparison_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (a₀ : Nat) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {τ : K} (tp : 0<τ)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (Z A : Fin (d+1) → Fin (d+1) → K) (o : Fin (d+1))
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F Z) (af : MatrixEval ρ (SeriesAdjugate.adjugate F) A) (ane : A o o≠0) :
    ∃ (w : Fin (d+1) → K) (a b : Nat) (e₀ : K),
      w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      a₀≤a ∧ a+a≤b ∧ 0<e₀ ∧
      ∀ (X : M K (d+1))
        (_px : Polynomial X) (_dx : DeepMatrix 1 X)
        (_tx : det X=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub X F))
        (_eb : NormBound r.val e₀ (sub X F))
        (U V : Unit K (d+1) r) (B : Fin (d+1) → Fin (d+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V)
        (_comp : compose F V.f=compose U.f X)
        (_ue : MatrixEval ρ U.f B) (_pos : 0<PerronDivision.rowMul w B o)
        (_tr : Triple (Fin (d+2))) (u v : W (Fin (d+2)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=(appendUnit U)⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=(appendUnit V)⁻¹),
        Trace (stable_matrix (appendSlot X)) (stable_matrix (appendSlot F)) a τ
          (stable (appendUnit U)) (stable (appendUnit V)) := by
  obtain ⟨bound,bp,Bf⟩ := polynomial_bound F r.val r.property pf
  have dp := PerronMinorStable.mag_pos ane
  obtain ⟨a,b,e₀,ha,ab,ep,H⟩ := uniform_family_trace Fl arch a₀ hp hr rl tp factor bp dp o
  obtain ⟨w,wo,wv,span,G⟩ := H F Z A pf df dt fv af (IsPreorder.le_refl _) Bf
  exact ⟨w,a,b,e₀,wo,wv,span,ha,ab,ep,G⟩

#print axioms uniform_comparison_trace

/-- The comparison certificates can be supplied before padding.
Their exact derivations and actions survive the common added slot. -/
theorem uniform_original_family_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (a₀ : Nat) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {τ : K} (tp : 0<τ)
    {f : Nat → K} (factor : StableFactorization r.val f)
    {bound den : K} (bp : 0≤bound) (dp : 0<den) (o : Fin (d+1)) :
    ∃ (a b : Nat) (e₀ : K), a₀≤a ∧ a+a≤b ∧ 0<e₀ ∧
      ∀ (F : M K (d+1)) (Z A : Fin (d+1) → Fin (d+1) → K),
      Polynomial F → DeepMatrix 1 F → det F=normalized ρ f →
      MatrixEval ρ F Z → MatrixEval ρ (SeriesAdjugate.adjugate F) A →
      den≤IntegralRounding.magnitude (A o o) → NormBound r.val bound F →
      ∃ (w : Fin (d+1) → K), w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      ∀ (X : M K (d+1))
        (_px : Polynomial X) (_dx : DeepMatrix 1 X)
        (_tx : det X=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub X F))
        (_eb : NormBound r.val e₀ (sub X F))
        (U V : Unit K (d+1) r) (B : Fin (d+1) → Fin (d+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V)
        (_comp : compose F V.f=compose U.f X)
        (_ue : MatrixEval ρ U.f B) (_pos : 0<PerronDivision.rowMul w B o)
        (_tr : Triple (Fin (d+1))) (u v : W (Fin (d+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=U⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=V⁻¹),
        Trace (stable_matrix (appendSlot X)) (stable_matrix (appendSlot F)) a τ
          (stable (appendUnit U)) (stable (appendUnit V)) := by
  obtain ⟨a,b,e₀,ha,ab,ep,H⟩ :=
    uniform_family_trace Fl arch a₀ hp hr rl tp factor bp dp o
  refine ⟨a,b,e₀,ha,ab,ep,?_⟩
  intro F Z A pf df dt fv af aden Bf
  obtain ⟨w,wo,wv,span,H⟩ := H F Z A pf df dt fv af aden Bf
  refine ⟨w,wo,wv,span,?_⟩
  intro X px dx tx late bound U V B ud vd comp ue pos tr u v hu hv eu ev
  let t : Triple (Fin (d+2)) := ⟨tr.a.castSucc,tr.b.castSucc,tr.c.castSucc,
    fun h=>tr.ab (Fin.castSucc_inj.mp h),fun h=>tr.bc (Fin.castSucc_inj.mp h),
    fun h=>tr.ac (Fin.castSucc_inj.mp h)⟩
  exact H X px dx tx late bound U V B ud vd comp ue pos t
    (PerronAppendWord.appendW u) (PerronAppendWord.appendW v)
    (PerronAppendWord.appendW_certificate hu) (PerronAppendWord.appendW_certificate hv)
    (PerronAppendWord.appendW_endpoint u eu) (PerronAppendWord.appendW_endpoint v ev)

/-- Fixed reference specialization. -/
theorem uniform_original_trace (Fl : IntegralRounding.Floor K) (arch : Arch K)
    (a₀ : Nat) (hp : 0<ρ) (hr : ρ<r.val) (rl : r.val<1)
    {τ : K} (tp : 0<τ)
    {f : Nat → K} (factor : StableFactorization r.val f)
    (F : M K (d+1)) (Z A : Fin (d+1) → Fin (d+1) → K) (o : Fin (d+1))
    (pf : Polynomial F) (df : DeepMatrix 1 F) (dt : det F=normalized ρ f)
    (fv : MatrixEval ρ F Z) (af : MatrixEval ρ (SeriesAdjugate.adjugate F) A) (ane : A o o≠0) :
    ∃ (w : Fin (d+1) → K) (a b : Nat) (e₀ : K),
      w o=1 ∧ PerronDivision.rowMul w Z=(fun _=>0) ∧
      (∀ z, PerronDivision.rowMul z Z=(fun _=>0) → ∃ k : K,z=(fun j=>k*w j)) ∧
      a₀≤a ∧ a+a≤b ∧ 0<e₀ ∧
      ∀ (X : M K (d+1))
        (_px : Polynomial X) (_dx : DeepMatrix 1 X)
        (_tx : det X=normalized ρ f)
        (_late : AnalyticMatrix.Delayed (b+b) (sub X F))
        (_eb : NormBound r.val e₀ (sub X F))
        (U V : Unit K (d+1) r) (B : Fin (d+1) → Fin (d+1) → K)
        (_ud : DeepSL (b+b) U) (_vd : DeepSL (b+b) V)
        (_comp : compose F V.f=compose U.f X)
        (_ue : MatrixEval ρ U.f B) (_pos : 0<PerronDivision.rowMul w B o)
        (_tr : Triple (Fin (d+1))) (u v : W (Fin (d+1)))
        (_hu : Rel (DelaySort.top b) false u 1) (_hv : Rel (DelaySort.top b) false v 1)
        (_eu : OrderedWordEndpoint.readW r u=U⁻¹)
        (_ev : OrderedWordEndpoint.readW r v=V⁻¹),
        Trace (stable_matrix (appendSlot X)) (stable_matrix (appendSlot F)) a τ
          (stable (appendUnit U)) (stable (appendUnit V)) := by
  obtain ⟨bound,bp,Bf⟩ := polynomial_bound F r.val r.property pf
  have dp := PerronMinorStable.mag_pos ane
  obtain ⟨a,b,e₀,ha,ab,ep,H⟩ := uniform_original_family_trace Fl arch a₀ hp hr rl tp factor bp dp o
  obtain ⟨w,wo,wv,span,G⟩ := H F Z A pf df dt fv af (IsPreorder.le_refl _) Bf
  exact ⟨w,a,b,e₀,wo,wv,span,ha,ab,ep,G⟩

#print axioms uniform_original_trace
end SFTDimension.PerronComparisonTrace

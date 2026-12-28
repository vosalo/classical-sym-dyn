import SFTDimension.PerronInitialCorrection
import SFTDimension.RankFreePerronDivision

/-! The normalized Perron correction is an actual delayed polynomial
shear, not a division by an uncontrolled power of the root. -/
namespace SFTDimension.RankFreePerronShear
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open PerronInitialShear StableFactorInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

def RowBound (b : K) (w : Fin d → K) : Prop :=
  sum d (fun i=>magnitude (w i))≤b

def EvalBound (b : K) (J : Fin d → Fin d → K) : Prop :=
  ∀ i, RowBound b (J i)

theorem rowError_bound_sum (q : Fin d → Nat → K) (o : Fin d)
    {c : K} (cp : 0≤c) (hb : ∀ n,sum d (fun j=>mass r.val (q j) n)≤c) :
    NormBound r.val c (rowError o q) := by
  intro n i
  by_cases e : i=o
  · subst i; simpa only [rowError,if_pos rfl] using hb n
  · simp only [rowError,if_neg e,SeriesDeterminant.mass_zero]
    rw [sum_zero _ (fun _=>rfl)]
    exact cp

/-- Summing the entire row before estimating preserves the constant 1
in polynomial evaluation at any smaller nonnegative radius. -/
theorem matrix_eval_row_bound {A : M K d} {V : Fin d → Fin d → K}
    (ρp : 0≤ρ) (hr : ρ≤r.val) {b : K} (ev : MatrixEval ρ A V)
    (bound : NormBound r.val b A) : EvalBound b V := by
  intro i
  let P (j : Fin d) : List K := Classical.choose (ev i j)
  have pe : ∀ j, PerronDivision.coeff (P j)=A i j := fun j=>(Classical.choose_spec (ev i j)).1
  have pv : ∀ j, PerronDivision.eval ρ (P j)=V i j := fun j=>(Classical.choose_spec (ev i j)).2
  obtain ⟨N,hn⟩ := PerronInitialCorrection.finite_uniform d
    (fun j n=> (P j).length≤n) (fun j=>⟨(P j).length,fun n h=>h⟩)
  unfold RowBound
  apply IsPreorder.le_trans _ _ _ _ (bound N i)
  apply sum_mono
  intro j
  rw [←pv j]
  have z := PerronDivision.abs_eval_le ρ r.val ρp hr (P j)
  apply IsPreorder.le_trans _ _ _ z
  rw [←norm_mass_len,pe j]
  exact mass_monotone r.property _ (hn j N (Nat.le_refl _))

theorem left_correction_rank_free (hp : 0<ρ) (hr : ρ≤r.val)
    (o : Fin (d+1)) (F X : M K (d+1)) (V W J : Fin (d+1) → Fin (d+1) → K)
    (w v : Fin (d+1) → K) (wn : w o=1) (wf : PerronDivision.rowMul w V=fun _=>0)
    (data : MinorData o W J v)
    (fv : MatrixEval ρ F V) (xv : MatrixEval ρ X W)
    (late : AnalyticMatrix.Delayed h (sub X F))
    {a c e : K} (ap : 0≤a) (cp : 0≤c) (ep : 0≤e)
    (wb : RowBound a w) (jb : EvalBound c J)
    (eb : NormBound r.val e (sub X F)) :
    ∃ L : Unit K (d+1) r, DeepSL h L ∧
      (∃ U T, MatrixEval ρ L.f U ∧ MatrixEval ρ L.g T ∧
        PerronDivision.rowMul w U=v ∧ PerronDivision.rowMul v T=w) ∧
      NormBound r.val (a*c*e) (sub L.f I) ∧
      NormBound r.val (a*c*e) (sub L.g I) := by
  have ρp : 0≤ρ := by grind
  obtain ⟨P,Pe,Pv,_Pb⟩ := (xv.sub fv).lists (entry_of_norm r.property eb)
  obtain ⟨q,qo,_mon,ql,align,bd,iv⟩ :=
    PerronDivision.align_minor ρ r.val ρp hr o w v wn data.normal V W J P h
      (fun i j n hn=>by rw [Pe i j]; exact late i j n hn)
      (fun i j=>by rw [Pv i j]; grind) wf data.null data.inv
  have Pb (i : Fin (d+1)) : sum (d+1) (fun j=>PerronDivision.norm r.val (P i j))≤e := by
    obtain ⟨N,hn⟩ := PerronInitialCorrection.finite_uniform (d+1)
      (fun j n=> (P i j).length≤n) (fun j=>⟨(P i j).length,fun n h=>h⟩)
    apply IsPreorder.le_trans _ _ _ _ (eb N i)
    apply sum_mono
    intro j
    rw [←norm_mass_len,Pe]
    exact mass_monotone r.property _ (hn j N (Nat.le_refl _))
  let vMass (k : Fin (d+1)) := sum (d+1) (fun i=>magnitude (w i)*PerronDivision.norm r.val (P i k))
  have vm_nonneg (k : Fin (d+1)) : 0≤vMass k := by
    unfold vMass
    have q := sum_mono (f:=fun _ : Fin (d+1)=>(0:K))
      (g:=fun i=>magnitude (w i)*PerronDivision.norm r.val (P i k))
      (fun i=>OrderedRing.mul_nonneg (mag_nonneg _) (PerronDivision.norm_nonneg r.property _))
    rwa [sum_zero _ (fun _=>rfl)] at q
  have vm_bound : sum (d+1) vMass≤a*e := by
    unfold vMass
    rw [PerronDivision.sum_swap]
    have t : sum (d+1) (fun i=>sum (d+1)
        (fun k=>magnitude (w i)*PerronDivision.norm r.val (P i k))) ≤
        sum (d+1) (fun i=>magnitude (w i)*e) := by
      apply sum_mono
      intro i
      rw [sum_scalar_mul]
      exact OrderedRing.mul_le_mul_of_nonneg_left (Pb i) (mag_nonneg _)
    rw [sum_mul_scalar] at t
    exact IsPreorder.le_trans _ _ _ t (OrderedRing.mul_le_mul_of_nonneg_right wb ep)
  let C := a*c*e
  have Cp : 0≤C := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ap cp) ep
  have qbound : ∀ n,sum (d+1) (fun j=>mass r.val (PerronDivision.coeff (q j)) n)≤C := by
    intro n
    have e₁ : sum (d+1) (fun j=>mass r.val (PerronDivision.coeff (q j)) n)≤
        sum (d+1) (fun j=>sum (d+1) (fun k=>magnitude (J k j)*vMass k)) := by
      apply sum_mono
      intro j
      exact IsPreorder.le_trans _ _ _ (PerronDivision.mass_coeff _ r.property _ _) (bd j)
    rw [PerronDivision.sum_swap] at e₁
    have e₂ : sum (d+1) (fun k=>sum (d+1) (fun j=>magnitude (J k j)*vMass k))≤
        sum (d+1) (fun k=>c*vMass k) := by
      apply sum_mono
      intro k
      rw [sum_mul_scalar]
      exact OrderedRing.mul_le_mul_of_nonneg_right (jb k) (vm_nonneg k)
    rw [sum_scalar_mul] at e₂
    have e₃ := OrderedRing.mul_le_mul_of_nonneg_left vm_bound cp
    unfold C
    have eq : c*(a*e)=a*c*e := by grind
    rw [eq] at e₃
    exact IsPreorder.le_trans _ _ _ e₁ (IsPreorder.le_trans _ _ _ e₂ e₃)
  have z : PerronDivision.coeff (q o)=fun _=>0 := by rw [qo]; rfl
  have bound := rowError_bound_sum (r:=r) (fun j=>PerronDivision.coeff (q j)) o Cp qbound
  let L := rowUnit o z Cp bound
  let E := fun j=>PerronDivision.eval ρ (q j)
  have Qev := rowError_eval (ρ:=ρ) o E (fun j=>⟨q j,rfl,rfl⟩)
  have Lev := (MatrixEval.ident (K:=K) (ρ:=ρ) (d+1)).add Qev
  have Tev := (MatrixEval.ident (K:=K) (ρ:=ρ) (d+1)).sub Qev
  have f : MatrixEval ρ L.f (fun i j=>(if i=j then 1 else 0)+(if i=o then E j else 0)) := Lev
  have g : MatrixEval ρ L.g (fun i j=>(if i=j then 1 else 0)-(if i=o then E j else 0)) := Tev
  have dL := rowUnit_deep o z Cp bound ql
  have ed := rowUnit_dev o z Cp bound
  refine ⟨L,dL,⟨_,_,f,g,?_,?_⟩,ed⟩
  · rw [rowMul_shear]; exact align
  · rw [rowMul_revShear,←align]; exact iv ρ w

#print axioms matrix_eval_row_bound
#print axioms left_correction_rank_free
end SFTDimension.RankFreePerronShear

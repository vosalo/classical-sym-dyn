import SFTDimension.RankFreeReferenceAdjugate
import SFTDimension.RankFreePerronMinor

/-! Spectral stability in growing rank when the reference with one row
replaced is uniformly invertible. No ambient-rank mass factor is
hidden in the cofactor threshold, normalized Perron row, or finite
polynomial inverse certificate. -/
namespace SFTDimension.RankFreeSpectralReference
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant SeriesAdjugate PerronLift
open PolynomialEval PerronMinorStable PerronMinorBounds PerronRootLift
open RankFreeReferenceAdjugate RankFreePerronMinor RankFreePerronShear StableFactorInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open Field.IsOrdered
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d n : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem scalar_eval_bound {x : Nat→K} {v B : K}
    (hp : 0≤ρ) (hr : ρ≤r.val) (ev : Eval ρ x v)
    (bound : ∀ n,mass r.val x n≤B) : magnitude v≤B := by
  obtain ⟨P,_,eq,bd⟩ := ev.list_mass bound
  rw [←eq]
  exact IsPreorder.le_trans _ _ _ (PerronDivision.abs_eval_le ρ r.val hp hr P) bd

theorem row_replaced_deep (X : Mat K d) (xd : DeepMatrix 1 X) (o : Fin d) :
    DeepMatrix 1 (replaceRow X o (basis o)) := by
  intro i j l h
  by_cases q : i=o
  · subst i; unfold replaceRow basis
    rw [if_pos rfl]
    by_cases e : o=j <;> simp [e]
  · unfold replaceRow
    rw [if_neg q,xd i j l h]

theorem row_replacement_residue (X : Mat K d) (o : Fin d) (xd : DeepMatrix 1 X)
    {R : K} (Rp : 0≤R) (xb : NormBound r.val R X) :
    let P := sub X (replaceRow X o (basis o))
    AnalyticMatrix.Delayed 1 P ∧ (∀i,i≠o→P i=fun _ _=>0) ∧ NormBound r.val (R+1) P := by
  dsimp only
  have gd := row_replaced_deep X xd o
  have dly : AnalyticMatrix.Delayed 1 (sub X (replaceRow X o (basis o))) := by
    intro i j l h
    unfold sub add neg; rw [xd i j l h,gd i j l h]
    grind
  have sup (i : Fin d) (hi : i≠o) :
      sub X (replaceRow X o (basis o)) i=fun _ _=>0 := by
    funext j l; unfold sub add neg replaceRow; rw [if_neg hi]; grind
  refine ⟨dly,sup,?_⟩
  intro n i
  by_cases q : i=o
  · subst i
    change sum d (fun j=>mass r.val (fun l=>X o j l+ -((replaceRow X o (basis o)) o j l)) n)≤_
    have e : (replaceRow X o (basis o)) o=basis o := by simp [replaceRow]
    rw [e]
    have t := sum_mono (f:=fun j=>mass r.val (fun l=>X o j l+ -(basis o j l)) n)
      (g:=fun j=>mass r.val (X o j) n+mass r.val (basis o j) n)
      (fun j=>by
        have h := mass_add r.property (X o j) (fun l=>-(basis o j l)) n
        rwa [RankFreeEntryDet.mass_neg] at h)
    rw [sum_add] at t
    have e := norm_I (d:=d) (K:=K) r.val n o
    have p : I (K:=K) (d:=d) o=basis o := by
      funext j; by_cases q : o=j <;> simp [basis,I,identity,q]
    rw [p] at e
    exact IsPreorder.le_trans _ _ _ t (OrderedAdd.add_le_add (xb n o) e)
  · rw [show (fun j=>mass r.val (sub X (replaceRow X o (basis o)) i j) n) =
      fun _=>0 by funext j; rw [sup i q,SeriesDeterminant.mass_zero],sum_zero _ (fun _=>rfl)]
    grind

/-- All scales and norm bounds are chosen before the ambient rank. -/
theorem reference_spectral_uniform (arch : Arch K)
    (M D R a : K) (Mp : 0≤M) (Dp : 0≤D) (Rp : 0≤R) (ap : 0<a) :
    ∃ η A C : K, 0<η ∧ 0≤A ∧ 0≤C ∧ ∀ (d : Nat) (r : {x : K // 0≤x})
      (ρ : K) (_hp : 0≤ρ) (_hr : ρ≤r.val)
      (o : Fin d) (F X H : Mat K d) (W : Fin d→Fin d→K) (v0 : K),
      DeepMatrix 1 F → DeepMatrix 1 X →
      Polynomial X → Eval ρ (det X) 0 → MatrixEval ρ X W →
      Eval ρ (adjugate F o o) v0 → a≤magnitude v0 →
      compose H (replaceRow F o (basis o))=I →
      compose (replaceRow F o (basis o)) H=I →
      NormBound r.val M H → (∀ n,mass r.val (adjugate F o o) n≤D) →
      NormBound r.val R X →
      ∀ c : Fin d→K, (∀j,0≤c j) →
      (∀n i j,mass r.val (sub X F i j) n≤c j) → sum d c≤η →
      ∃ (V J : Fin d→Fin d→K) (v : Fin d→K),
        MatrixEval ρ (adjugate X) V ∧ NormBound r.val A (adjugate X) ∧
        MinorData o W J v ∧ RowBound C v ∧ EvalBound C J ∧
        (∃ P : Mat K d, Polynomial P ∧ MatrixEval ρ P J ∧ NormBound r.val C P) := by
  let c0 := a*(1+1:K)⁻¹
  have t : 0<(1+1:K) := by have := OrderedRing.zero_lt_one (R:=K); grind
  have cp : 0<c0 := OrderedRing.mul_pos ap (inv_pos_iff.mpr t)
  have ce : c0+c0=a := by
    unfold c0
    have h := Field.mul_inv_cancel (show (1+1:K)≠0 by grind)
    grind
  let M' := (1+1)*M
  let D' := D*(1+1)
  have mp : 0≤M' := OrderedRing.mul_nonneg (by grind) Mp
  have dp : 0≤D' := OrderedRing.mul_nonneg Dp (by grind)
  have lp : 0≤D*M' := OrderedRing.mul_nonneg Dp mp
  let h0 : K := (1+1)⁻¹
  have h0p : 0<h0 := inv_pos_iff.mpr t
  have h01 : h0<1 := by
    have h := Field.mul_inv_cancel (show (1+1:K)≠0 by grind)
    unfold h0; grind
  obtain ⟨α,αp,αs⟩ := arch.small h0 h0p M' mp
  obtain ⟨β,βp,βs⟩ := arch.small c0 cp (D*M') lp
  let η := if α≤β then α else β
  have ηp : 0<η := by unfold η; split <;> grind
  have ηα : η≤α := by unfold η; split <;> grind
  have ηβ : η≤β := by unfold η; split <;> grind
  obtain ⟨L,L1,u⟩ := rank_one_adjugate_uniform arch M' D' (R+1) mp dp (by grind)
  let A := (M'*L)*D'
  have A0 : 0≤A := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg mp (by grind)) dp
  let B := M'*D'
  have B0 : 0≤B := OrderedRing.mul_nonneg mp dp
  let C := (A+B)*c0⁻¹
  have C0 : 0≤C := OrderedRing.mul_nonneg (by grind) (by have := inv_pos_iff.mpr cp; grind)
  refine ⟨η,A,C,ηp,A0,C0,?_⟩
  intro d r ρ hp hr o F X H W v0 fd xd px root ev ef lower left right hb db xb c cn cap cs
  have small : M*sum d c+M*sum d c<1 := by
    have s := OrderedRing.mul_le_mul_of_nonneg_left (show sum d c≤α by grind) mp
    unfold M' at s αs
    grind
  obtain ⟨J,jl,jr,jb,jd,dbd,dd,aj⟩ :=
    cofactor_perturbation r.property F X H o fd xd left right Mp Dp hb db c cn cap small
  have err : D*(M*sum d c+M*sum d c)≤c0 := by
    have s := OrderedRing.mul_le_mul_of_nonneg_left (show sum d c≤β by grind) lp
    unfold M' at s βs
    grind
  have pab := row_replacement_residue (r:=r) X o xd Rp xb
  let G := replaceRow X o (basis o)
  let P := sub X G
  have p := u d r.val r.property o G J P (row_replaced_deep X xd o) pab.1 jl jr jb dbd pab.2.2 pab.2.1
  have eq : add G P=X := add_sub G X
  rw [eq] at p
  obtain ⟨V,vev⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite px)
  have diff := scalar_eval_bound hp hr ((vev o o).sub ef) (fun n=>IsPreorder.le_trans _ _ _ (dd n) err)
  have lb : c0≤magnitude (V o o) := by
    have z := mag_add (V o o) (-(V o o-v0))
    rw [show V o o+ -(V o o-v0)=v0 by grind,mag_neg] at z
    grind
  obtain ⟨Jv,v,data,vb,jev,pbd⟩ := minor_polynomial_data o hp hr px xd root ev vev cp B0 A0 lb p aj
  have ci : 0≤c0⁻¹ := by have := inv_pos_iff.mpr cp; grind
  have ac : A*c0⁻¹≤C := by unfold C; exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) ci
  have bc : B*c0⁻¹≤C := by unfold C; exact OrderedRing.mul_le_mul_of_nonneg_right (by grind) ci
  have poly : Polynomial (scaled (V o o)⁻¹ (adjugate G)) := by
    obtain ⟨N,hN⟩ := adjugate_finite (replaceRow_poly px o)
    exact ⟨N,fun i j l h=>by unfold scaled G; rw [hN i j l h,zero_mul]⟩
  have pbc := norm_mono pbd bc
  exact ⟨V,Jv,v,vev,p,data,IsPreorder.le_trans _ _ _ vb ac,matrix_eval_row_bound hp hr jev pbc,
    scaled (V o o)⁻¹ (adjugate G),poly,jev,pbc⟩

#print axioms row_replacement_residue
#print axioms reference_spectral_uniform
end SFTDimension.RankFreeSpectralReference

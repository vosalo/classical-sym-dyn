import SFTDimension.PerronRootLift

/-! Division entrywise by the same scalar factor is bounded in the
row-sum norm independently of rank. Sum the scalar inequalities
before applying the row bound: bounding every entry separately by
the full row bound would introduce a spurious rank factor. -/
namespace SFTDimension.PerronLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant StableFactorInverse
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast

private theorem commonBound {d : Nat} (f : Fin d → Nat) :
    ∃ N, ∀ i, f i≤N := by
  induction d with
  | zero => exact ⟨0,fun i=>Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨N,h⟩ := ih (fun i=>f i.castSucc)
    refine ⟨max N (f (Fin.last d)),fun i=>?_⟩
    by_cases e : i.val<d
    · have eq : i=(⟨i.val,e⟩ : Fin d).castSucc := Fin.ext rfl
      rw [eq]
      exact Nat.le_trans (h _) (Nat.le_max_left _ _)
    · have eq : i=Fin.last d := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [eq]
      exact Nat.le_max_right _ _

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
    {r : {x : K // 0≤x}} {ρ : K}

theorem matrix_quotient_rank_free (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (d h : Nat) (P : Fin d → Fin d → List K), 0<h →
      (∀ i j, PerronDivision.eval ρ (P i j)=0) →
      AnalyticMatrix.Delayed h (fromLists P) →
      ∃ Z : M K d, smul (normalized ρ f) Z=fromLists P ∧
        AnalyticMatrix.Delayed h Z ∧
        ∀ b, 0≤b → NormBound r.val b (fromLists P) →
          NormBound r.val (C*b) Z := by
  obtain ⟨B,bp,H⟩ := normalized_quotient_uniform arch hp (by grind : ρ≤r.val) factor
  obtain ⟨J,hJ⟩ := arch.unbounded (r.val-ρ) (by grind) B
  have jp : 0≤(J:K) := OrderedRing.natCast_nonneg
  refine ⟨(J:K),jp,?_⟩
  intro d h P hh roots late
  have ex (i j : Fin d) := H (P i j) (roots i j) hh (late i j)
  let Z : M K d := fun i j=>Classical.choose (ex i j)
  have Zs i j := Classical.choose_spec (ex i j)
  refine ⟨Z,?_,fun i j=>(Zs i j).2.1,?_⟩
  · funext i j
    unfold fromLists smul Z
    rw [SeriesInverse.comm]
    exact (Zs i j).1
  · intro b bn nb n i
    have entry (j : Fin d) :
        mass r.val (Z i j) n≤(J:K)*PerronDivision.norm r.val (P i j) := by
      have pn := PerronDivision.norm_nonneg r.property (P i j)
      have e := (Zs i j).2.2 n
      have l := OrderedRing.mul_le_mul_of_nonneg_left (show B≤(J:K)*(r.val-ρ) by grind) pn
      apply Classical.byContradiction
      intro bad
      have t := OrderedRing.mul_lt_mul_of_pos_left
        (show (J:K)*PerronDivision.norm r.val (P i j)<mass r.val (Z i j) n by grind)
        (show 0<r.val-ρ by grind)
      grind
    obtain ⟨N,hn⟩ := commonBound (fun j=>(P i j).length)
    have bound : sum d (fun j=>PerronDivision.norm r.val (P i j))≤b := by
      apply IsPreorder.le_trans _ _ _ _ (nb N i)
      apply sum_mono
      intro j
      rw [←norm_mass_len]
      exact mass_monotone r.property _ (hn j)
    have z := sum_mono entry
    rw [sum_scalar_mul] at z
    exact IsPreorder.le_trans _ _ _ z (OrderedRing.mul_le_mul_of_nonneg_left bound jp)

/-- Matrix-evaluation form of the same rank-free estimate, applicable
to polynomial comparison numerators. -/
theorem root_quotient_rank_free (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat → K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (d h : Nat) (N : M K d), 0<h →
      PolynomialEval.MatrixEval ρ N (fun _ _=>0) →
      AnalyticMatrix.Delayed h N →
      ∃ Z : M K d, smul (normalized ρ f) Z=N ∧
        AnalyticMatrix.Delayed h Z ∧
        ∀ b, 0≤b → NormBound r.val b N → NormBound r.val (C*b) Z := by
  obtain ⟨C,cp,H⟩ := matrix_quotient_rank_free arch hp hr factor
  refine ⟨C,cp,fun d h N hh ev dl=>?_⟩
  let P i j := Classical.choose (ev i j)
  have pe : fromLists P=N := by
    funext i j
    exact (Classical.choose_spec (ev i j)).1
  obtain ⟨Z,eq,de,nb⟩ := H d h P hh (fun i j=>(Classical.choose_spec (ev i j)).2)
    (by rwa [pe])
  rw [pe] at eq nb
  exact ⟨Z,eq,de,nb⟩

#print axioms matrix_quotient_rank_free
#print axioms root_quotient_rank_free
end SFTDimension.PerronLift

import SFTDimension.WeightedPerronPaths
import SFTDimension.SeedScaledChart

/-! Scalar singular division and polynomial row alignment retain the
individual discounted cap, provided right multiplication is measured
in the weighted column norm. -/
namespace SFTDimension.SeedScaledPerron
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open PerronInitialShear StableFactorInverse RankFreePerronShear RankFreePerronMinor
open RankFreePolynomialShear RankFreePerronLift AsymmetricGridRounding WeightFilteredAlgebra
open RankFreeCapNorm RankFreeDiscountNorm RankFreeEntryDet RankFreeReferenceAdjugate
open WeightedPerronLift PerronInitialCorrection WeightedPerronComparison
open PerronInitialPath PerronPathLift AnalyticJointError
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}
variable {w : Fin d→Nat} {b e : K}

theorem right_discount {A B : M K d} (bp : 0≤b) (ep : 0≤e)
    (a : Discount r.val e w A)
    (z : RightWeightBound r.val b (fun j=>r.val^w j) B) :
    Discount r.val (e*b) w (compose A B) :=
  ((a.entryCaps r.property ep).right_weighted r.property bp ep
    (fun _=>power_nonneg r.property _) z).2

theorem scaled_right_bound (x : K) {A : M K d}
    (a : RightWeightBound r.val b (fun j=>r.val^w j) A) :
    RightWeightBound r.val (b*magnitude x) (fun j=>r.val^w j) (scaled x A) := by
  intro n j
  change sum d (fun i=>r.val^w i*mass r.val (fun k=>A i j k*x) n)≤_
  simp only [mass_scale,←mul_assoc,sum_mul_scalar]
  have z := OrderedRing.mul_le_mul_of_nonneg_right (a n j) (mag_nonneg x)
  exact IsPreorder.le_trans _ _ _ z (by grind)

theorem right_bound_mono {A : M K d} {b' : K} (a : RightWeightBound r.val b (fun j=>r.val^w j) A)
    (le : b≤b') : RightWeightBound r.val b' (fun j=>r.val^w j) A :=
  fun n j=>IsPreorder.le_trans _ _ _ (a n j)
    (OrderedRing.mul_le_mul_of_nonneg_right le (power_nonneg r.property _))

/-- The factor-bound scalar remains independent of the width, the
individual cap, and the degree of the polynomial numerator. -/
theorem quotient_entry_uniform (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat→K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (P : List K) (z : Nat→K),
      PerronDivision.eval ρ P=0 → PerronDivision.coeff P 0=0 →
      mul (normalized ρ f) z=PerronDivision.coeff P →
      ∀ n,mass r.val z n≤C*PerronDivision.norm r.val P := by
  obtain ⟨B,bp,H⟩ := normalized_quotient_uniform arch hp (by grind : ρ≤r.val) factor
  obtain ⟨J,hJ⟩ := arch.unbounded (r.val-ρ) (by grind) B
  have jp : 0≤(J:K) := OrderedRing.natCast_nonneg
  refine ⟨(J:K),jp,?_⟩
  intro P z root p0 eq n
  obtain ⟨v,ve,_,bd⟩ := H P root (show 0<1 by omega)
    (fun i hi=>by rw [show i=0 by omega,p0])
  have zz : z=v := by
    apply scalar_cancel (normalized_constant factor hp)
    rw [SeriesInverse.comm z,SeriesInverse.comm v,eq,ve]
  rw [zz]
  have pn := PerronDivision.norm_nonneg r.property P
  have e := bd n
  have l := OrderedRing.mul_le_mul_of_nonneg_left (show B≤(J:K)*(r.val-ρ) by grind) pn
  apply Classical.byContradiction
  intro bad
  have t := OrderedRing.mul_lt_mul_of_pos_left
    (show (J:K)*PerronDivision.norm r.val P<mass r.val v n by grind)
    (show 0<r.val-ρ by grind)
  grind

theorem quotient_discount_uniform (arch : Arch K) (hp : 0<ρ) (hr : ρ<r.val)
    {f : Nat→K} (factor : StableFactorization r.val f) :
    ∃ C : K, 0≤C ∧ ∀ (d : Nat) (w : Fin d→Nat) (N Z : M K d) (e : K),
      MatrixEval ρ N (fun _ _=>0) → AnalyticMatrix.Delayed 1 N →
      smul (normalized ρ f) Z=N → Discount r.val e w N →
      Discount r.val (C*e) w Z := by
  obtain ⟨C,cp,H⟩ := quotient_entry_uniform arch hp hr factor
  refine ⟨C,cp,?_⟩
  intro d w N Z e ev late eq cap n i j
  obtain ⟨P,pe,pr⟩ := ev i j
  have p0 : PerronDivision.coeff P 0=0 := by
    have := late i j 0 (by omega)
    rwa [←pe] at this
  have z := congrFun (congrFun eq i) j
  change mul (Z i j) (normalized ρ f)=N i j at z
  rw [SeriesInverse.comm,←pe] at z
  have t := H P (Z i j) pr p0 z n
  rw [←norm_mass_len,pe] at t
  exact IsPreorder.le_trans _ _ _ t (by
    have v := OrderedRing.mul_le_mul_of_nonneg_left (cap P.length i j) cp
    rwa [←mul_assoc] at v)

theorem discount_dilate {A : M K d} {s : K} (sp : 0≤s) (s1 : s≤1)
    (g : Discount r.val e w A) : Discount r.val e w (dilate s A) := by
  intro n i j
  apply IsPreorder.le_trans _ _ _ _ (g n i j)
  apply monotone
  intro k hk
  unfold weight dilate
  rw [mag_mul,show magnitude (s^k)=s^k by unfold magnitude; rw [if_pos (power_nonneg sp k)]]
  have t := OrderedRing.mul_le_mul_of_nonneg_left (power_le_one sp s1 k) (mag_nonneg (A i j k))
  rw [mul_one] at t
  exact OrderedRing.mul_le_mul_of_nonneg_right t (power_nonneg r.property k)

theorem contract_discount (u : Unit K d r) {s : K} (hs : OnInterval s)
    (a : Discount r.val e w (sub u.f I)) (b : Discount r.val e w (sub u.g I)) :
    Discount r.val e w (sub (contract u s).f I) ∧ Discount r.val e w (sub (contract u s).g I) := by
  rw [contract_eval u hs]
  have t := discount_dilate hs.1 hs.2 a
  have v := discount_dilate hs.1 hs.2 b
  rw [dilate_sub,dilate_I] at t v
  exact ⟨t,v⟩

#print axioms quotient_discount_uniform
end SFTDimension.SeedScaledPerron

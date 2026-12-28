import SFTDimension.RankFreePolynomialShear
import SFTDimension.RankFreePerronLift

/-! The weighted column precision is preserved by the exact singular lift.
The proof uses the formal inverse of the scalar determinant (constant 1),
not a weighted-higher-order estimate on its analytic inverse. -/
namespace SFTDimension.WeightedPerronLift
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open PerronInitialShear StableFactorInverse RankFreePerronShear RankFreePerronMinor
open RankFreePolynomialShear RankFreePerronLift AsymmetricGridRounding WeightFilteredAlgebra
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem weighted_left (w : Fin d→Nat) (A : M K d) {B : M K d}
    (b : WM (fun _=>0) w h B) : WM (fun _=>0) w h (compose A B) := by
  intro i j n hn
  dsimp only at hn
  unfold compose
  apply sum_zero
  intro k
  unfold mul
  apply sum_zero
  intro l
  dsimp only
  rw [b k j _ (by dsimp only; have := l.isLt; omega),Semiring.mul_zero]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem weighted_scalar_cancel {w : Fin d→Nat} {p : Nat→K} {A : M K d}
    (p0 : p 0=1) (a : WM (fun _=>0) w h (smul p A)) :
    WM (fun _=>0) w h A := by
  let v : Nat → K := fun n => p n-unit K n
  have v0 : v 0=0 := by unfold v; simp [p0,unit]; grind
  have pv : plus v=p := by funext n; unfold plus v; grind
  have inv := inverse v0
  rw [pv] at inv
  intro i j n hn
  have e : mul (smul p A i j) (plus (err v))=A i j := by
    change mul (mul (A i j) p) (plus (err v))=A i j
    rw [SeriesDeterminant.assoc,inv,mul_unit]
  rw [←e]
  exact delayed_mul (fun k hk=>a i j k hk) _ n hn

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem weighted_numerator {w : Fin d→Nat} {F X L : M K d}
    (x : WA w X) (l : WM (fun _=>0) w h (sub L I))
    (nx : WM (fun _=>0) w h (sub X F)) :
    WM (fun _=>0) w h (compose (adjugate F) (sub (compose L X) F)) := by
  rw [numerator_decomposition]
  exact weighted_left w _ ((weighted_right l x).add nx)

/-- Any exact lift through a scalar determinant with constant 1 keeps
the same one-sided weighted precision as the left comparison. -/
theorem lift_weighted_delay {w : Fin d→Nat} {p : Nat→K}
    {F X : M K d} {L R : Unit K d r} (p0 : p 0=1) (fa : WA w F) (xa : WA w X)
    (diff : WM (fun _=>0) w h (sub X F))
    (lf : WM (fun _=>0) w h (sub L.f I))
    (lg : WM (fun _=>0) w h (sub L.g I))
    (re : smul p (sub R.f I)=compose (adjugate F) (sub (compose L.f X) F))
    (ge : smul p (sub R.g I)=compose (adjugate X) (sub (compose L.g F) X)) :
    WM (fun _=>0) w h (sub R.f I) ∧ WM (fun _=>0) w h (sub R.g I) := by
  have rev : WM (fun _=>0) w h (sub F X) := by
    rw [show sub F X=neg (sub X F) by funext i j n; unfold sub add neg; grind]
    exact diff.neg
  exact ⟨weighted_scalar_cancel p0 (re ▸ weighted_numerator xa lf diff),
    weighted_scalar_cancel p0 (ge ▸ weighted_numerator fa lg rev)⟩

#print axioms lift_weighted_delay
end SFTDimension.WeightedPerronLift

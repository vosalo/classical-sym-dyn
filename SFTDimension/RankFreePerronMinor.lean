import SFTDimension.RankFreePerronShear

/-! A rank-free polynomial inverse numerator for the normalized Perron row.
The deleted row is replaced by a basis row. Its inverse is needed only at
ρ, but its polynomial representative preserves valuation filtrations. -/
namespace SFTDimension.RankFreePerronMinor
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open PerronInitialShear StableFactorInverse RankFreePerronShear
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {ρ : K} {r : {x : K // 0≤x}}

def scaled (c : K) (A : M K d) : M K d := fun i j n=>A i j n*c

theorem scaled_eval {A : M K d} {V : Fin d → Fin d → K}
    (ev : MatrixEval ρ A V) (c : K) : MatrixEval ρ (scaled c A) (fun i j=>V i j*c) :=
  fun i j=>(ev i j).scale c

theorem scaled_bound {A : M K d} {b : K} (c : K) (ab : NormBound r.val b A) :
    NormBound r.val (b*magnitude c) (scaled c A) := by
  intro n i
  change sum d (fun j=>mass r.val (fun k=>A i j k*c) n)≤_
  simp only [mass_scale,sum_mul_scalar]
  exact OrderedRing.mul_le_mul_of_nonneg_right (ab n i) (mag_nonneg _)

theorem minor_polynomial_data {X : M K d} {W A : Fin d → Fin d → K}
    (o : Fin d) (hp : 0≤ρ) (hr : ρ≤r.val) (px : Polynomial X) (dx : DeepMatrix 1 X)
    (root : Eval ρ (det X) 0) (ev : MatrixEval ρ X W)
    (av : MatrixEval ρ (adjugate X) A)
    {c b m : K} (cp : 0<c) (mp : 0≤m) (bp : 0≤b) (den : c≤magnitude (A o o))
    (ab : NormBound r.val b (adjugate X))
    (gb : NormBound r.val m (adjugate (replaceRow X o (basis o)))) :
    ∃ (J : Fin d → Fin d → K) (v : Fin d→K), MinorData o W J v ∧
      RowBound (b*c⁻¹) v ∧
      MatrixEval ρ (scaled (A o o)⁻¹ (adjugate (replaceRow X o (basis o)))) J ∧
      NormBound r.val (m*c⁻¹) (scaled (A o o)⁻¹ (adjugate (replaceRow X o (basis o)))) := by
  have aNe : A o o≠0 := by
    intro z; rw [z,magnitude,if_pos (show (0:K)≤0 by grind)] at den
    grind
  let v : Fin d → K := fun j=>(A o o)⁻¹*A o j
  let G := replaceRow X o (basis o)
  let V : Fin d → Fin d → K := fun i j=>if i=o then (if j=o then 1 else 0) else W i j
  have Vev : MatrixEval ρ G V := replaceRow_eval ev o
  have Gp := replaceRow_poly px o
  obtain ⟨B,bev⟩ := matrix_eval_exists (ρ:=ρ) (adjugate_finite Gp)
  let J : Fin d → Fin d → K := fun i j=>B i j*(A o o)⁻¹
  have Gev : Eval ρ (det G) (A o o) := av o o
  have evProd := Vev.mul bev
  rw [adjugate_left] at evProd
  have eq := MatrixEval.unique evProd (smul_eval Gev (MatrixEval.ident (K:=K) (ρ:=ρ) d))
  refine ⟨J,v,⟨?_,?_,?_⟩,?_,scaled_eval bev _,?_⟩
  · unfold v; rw [CommSemiring.mul_comm,Field.mul_inv_cancel aNe]
  · have nu : PerronDivision.rowMul (A o) W=fun _=>0 :=
      congrFun (adjugate_null dx root ev av) o
    unfold v; rw [PerronDivision.row_scale,nu]
    funext j; exact Semiring.mul_zero _
  · intro i j hi
    have hij := congrFun (congrFun eq i) j
    unfold matMul at hij
    change sum d (fun k=>V i k*B k j)=(if i=j then 1 else 0)*A o o at hij
    unfold V at hij
    simp only [if_neg hi] at hij
    unfold PerronDivision.matMul PerronDivision.rowMul J
    have h : (fun k=>W i k*(B k j*(A o o)⁻¹))=(fun k=>(W i k*B k j)*(A o o)⁻¹) := by
      funext k; grind
    rw [h,sum_mul_scalar,hij,mul_assoc,Field.mul_inv_cancel aNe,mul_one]
  · have a := matrix_eval_row_bound hp hr av ab o
    unfold RowBound at a ⊢
    unfold v
    simp only [mag_mul,sum_scalar_mul]
    have z := OrderedRing.mul_le_mul_of_nonneg_left a (mag_nonneg ((A o o)⁻¹))
    have t := OrderedRing.mul_le_mul_of_nonneg_left (mag_lower_inv cp den) bp
    exact IsPreorder.le_trans _ _ _ z (by have eq : magnitude (A o o)⁻¹*b=b*magnitude (A o o)⁻¹ := CommSemiring.mul_comm _ _; rw [eq]; exact t)
  · exact norm_mono (scaled_bound ((A o o)⁻¹) gb)
      (OrderedRing.mul_le_mul_of_nonneg_left (mag_lower_inv cp den) mp)

#print axioms minor_polynomial_data
end SFTDimension.RankFreePerronMinor

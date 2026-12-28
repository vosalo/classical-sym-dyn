import SFTDimension.UniformCofactorLower
import SFTDimension.StableFactorPositivity
import SFTDimension.FinitePolynomialSign

/-! Finite positivity is a consequence of
any normalized polynomial's stable inverse, over any Archimedean ordered
field. No matrix-specific determinant approximants, continuity of an
infinite evaluation, algebraic closure, or completeness are invoked.
-/
namespace SFTDimension.StableInverseSign
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (magnitude)
open PerronDivision (coeff eval norm)
open PolynomialEval StableFactorInverse StableFactorPositivity Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {r : K}

def cut (g : Nat→K) (N : Nat) : Nat→K := fun n=>if n<N then g n else 0

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem cut_eval (g : Nat→K) (N : Nat) (s : K) :
    Eval s (cut g N) (eval s (polyList g N)) :=
  ⟨_,funext (coeff_polyList g N),rfl⟩

theorem cut_bound (rp : 0≤r) (g : Nat→K) (N n : Nat) :
    mass r (cut g N) n≤mass r g n := by
  unfold mass
  apply monotone
  intro j hj
  unfold weight cut
  by_cases le:j<N
  · rw [if_pos le]
    exact IsPreorder.le_refl _
  · rw [if_neg le,show magnitude (0:K)=0 by unfold magnitude;split <;> grind,zero_mul]
    exact OrderedRing.mul_nonneg (mag_nonneg _) (IntegralRounding.power_nonneg rp j)

/-- The gap is uniform even at the covered radius itself. -/
theorem gap_of_inverse (arch : Arch K) (rp : 0≤r) (P : List K)
    (inv : StableInv r (coeff P)) :
    ∃ δ : K,0<δ ∧ ∀ s,0≤s→s≤r→δ≤magnitude (eval s P) := by
  obtain ⟨g,e,B,bp,bd⟩:=inv
  let C := norm r P
  have Cp : 0≤C:=PerronDivision.norm_nonneg rp P
  have twop : 0<(2:K) := by grind [OrderedRing.zero_lt_one (R:=K)]
  have halfp : 0<(1:K)/2 := by
    rw [Field.div_eq_mul_inv,one_mul]
    exact inv_pos_iff.mpr twop
  obtain ⟨ε,ep,eC⟩:=arch.small ((1:K)/2) halfp C Cp
  obtain ⟨N,tail⟩:=tail_small arch rp g B bd ep
  let T := cut g N
  have te (n : Nat) : mass r (fun k=>T k-g k) n≤ε:=tail n
  have iden : (fun k=>mul (coeff P) T k-unit K k)=mul (coeff P) (fun k=>T k-g k) := by
    rw [←e,show (fun k=>T k-g k)=(fun k=>T k+ -g k) by funext k;grind,right_add,
      SeriesInverse.comm (coeff P) (fun k=> -g k),left_neg,SeriesInverse.comm g (coeff P)]
    funext k;grind
  have ferr (n : Nat) : mass r (fun k=>mul (coeff P) T k-unit K k) n≤C*ε := by
    rw [iden]
    apply IsPreorder.le_trans _ _ _ (scalar_product rp _ _ n)
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (finite_mass rp P n)
        (mass_nonneg rp _ n))
      (OrderedRing.mul_le_mul_of_nonneg_left (te n) Cp)
  let D := B+1
  have Dp : 0<D:=by unfold D;grind [OrderedRing.zero_lt_one (R:=K)]
  let δ := ((1:K)/2)/D
  have δp : 0<δ:=by
    unfold δ
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos halfp (inv_pos_iff.mpr Dp)
  have δD : δ*D=(1:K)/2:=Field.div_mul_cancel (by grind)
  refine ⟨δ,δp,fun s sp sr=>?_⟩
  let v := eval s P
  let z := eval s (polyList g N)
  have ve : Eval s (coeff P) v := ⟨P,rfl,rfl⟩
  have Ze : Eval s T z := cut_eval g N s
  have de : Eval s (fun k=>mul (coeff P) T k-unit K k) (v*z-1) := (ve.mul Ze).sub Eval.one
  have err := UniformCofactorLower.abs_eval sp sr de ferr
  have err' : magnitude (v*z-1)≤(1:K)/2 := IsPreorder.le_trans _ _ _ err eC
  have upper (n : Nat) : mass r T n≤B := IsPreorder.le_trans _ _ _ (cut_bound rp g N n) (bd n)
  have zb := UniformCofactorLower.abs_eval sp sr Ze upper
  have lower : (1:K)/2≤v*z := by unfold magnitude at err';split at err' <;> grind
  have pm : magnitude v*magnitude z=v*z := by
    rw [←mag_mul,show magnitude (v*z)=v*z from if_pos (by grind)]
  have zm : magnitude z≤D := by unfold D;grind
  have b := OrderedRing.mul_le_mul_of_nonneg_left zm (mag_nonneg v)
  rw [pm] at b
  have c := IsPreorder.le_trans _ _ _ lower b
  change δ≤magnitude v
  apply Classical.byContradiction
  intro neq
  have p := OrderedRing.mul_lt_mul_of_pos_right (show magnitude v<δ by grind) Dp
  rw [δD] at p
  grind

/-- The positivity field of the new certificate follows from inverse
mass and normalization. A finite Horner grid is sufficient to propagate
the sign; no real intermediate value theorem is a premise. -/
theorem positive_of_inverse (arch : Arch K) (rp : 0≤r) (P : List K)
    (constant : coeff P 0=1) (inv : StableInv r (coeff P)) :
    ∀ s,0≤s→s≤r→0<eval s P := by
  obtain ⟨δ,dp,gap⟩:=gap_of_inverse arch rp P inv
  exact FinitePolynomialSign.positive_of_gap arch rp dp P constant gap

#print axioms gap_of_inverse
#print axioms positive_of_inverse
end SFTDimension.StableInverseSign

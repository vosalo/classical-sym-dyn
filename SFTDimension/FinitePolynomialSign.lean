import SFTDimension.PerronMinorStable

/-! 
A finite positive-sign interpolation from a uniform lower bound on
absolute polynomial value. Horner recursion replaces powers or a
real intermediate-value theorem. -/
namespace SFTDimension.FinitePolynomialSign
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse
open IntegralRounding (magnitude)
open PerronDivision (eval norm coeff)
open Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def lip (r : K) : List K → K
  | [] => 0
  | _::p => r*lip r p+norm r p

theorem lip_nonneg {r : K} (rp : 0≤r) (p : List K) : 0≤lip r p := by
  induction p with
  | nil => exact IsPreorder.le_refl _
  | cons a p ih =>
    have t := OrderedRing.mul_nonneg rp ih
    have u := PerronDivision.norm_nonneg rp p
    unfold lip
    grind

theorem horner_lip {r x y : K} (xp : 0≤x) (yp : 0≤y)
    (xr : x≤r) (yr : y≤r) (p : List K) :
    magnitude (eval x p-eval y p) ≤ lip r p*magnitude (x-y) := by
  have rp : 0≤r := IsPreorder.le_trans _ _ _ xp xr
  induction p with
  | nil =>
    simp only [eval,lip,magnitude,zero_mul]; grind
  | cons a p ih =>
    have e : eval x (a::p)-eval y (a::p)=
        x*(eval x p-eval y p)+(x-y)*eval y p := by
      simp only [eval]
      grind
    rw [e]
    have t := mag_add (x*(eval x p-eval y p)) ((x-y)*eval y p)
    rw [mag_mul,mag_mul,
      show magnitude x=x from if_pos xp] at t
    have q := OrderedRing.mul_le_mul_of_nonneg_left ih xp
    have q' := OrderedRing.mul_le_mul_of_nonneg_right xr
      (OrderedRing.mul_nonneg (lip_nonneg rp p) (mag_nonneg (x-y)))
    have u := OrderedRing.mul_le_mul_of_nonneg_left
      (PerronDivision.abs_eval_le y r yp yr p) (mag_nonneg (x-y))
    unfold lip
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem eval_at_zero (p : List K) : eval (0:K) p=coeff p 0 := by
  cases p <;> simp [eval,coeff,zero_mul,add_zero]

/-- On a closed nonnegative interval, a polynomial of constant 1
with absolute value uniformly bounded below is everywhere positive.
All that is used is a finite rational/field mesh. -/
theorem positive_of_gap (arch : Arch K) {r δ : K} (rp : 0≤r)
    (dp : 0<δ) (P : List K) (constant : coeff P 0=1)
    (gap : ∀ s,0≤s→s≤r→δ≤magnitude (eval s P)) :
    ∀ s,0≤s→s≤r→0<eval s P := by
  intro s sp sr
  have lp := lip_nonneg rp P
  obtain ⟨H,hH⟩ := arch.unbounded δ dp (lip r P*r)
  have Hp : 0<H := by
    apply Classical.byContradiction; intro ng
    have z : H=0 := by omega
    subst H
    have n := OrderedRing.mul_nonneg lp rp
    rw [Semiring.natCast_zero,zero_mul] at hH
    grind
  have Hcp : (0:K)<(H:K) := OrderedRing.pos_natCast_of_pos _ Hp
  have Hi : 0<((H:K)⁻¹) := inv_pos_iff.mpr Hcp
  have iv : (H:K)*(H:K)⁻¹=1 := Field.mul_inv_cancel (by grind)
  let grid (j : Nat) := (j:K)*s*(H:K)⁻¹
  have g0 : grid 0=0 := by unfold grid; rw [natCast_zero,zero_mul,zero_mul]
  have gH : grid H=s := by unfold grid; grind
  have rg (j : Nat) (hj : j≤H) : 0≤grid j ∧ grid j≤r := by
    have n : (0:K)≤(j:K) := OrderedRing.natCast_nonneg
    have l : (j:K)≤(H:K) := OrderedRing.natCast_le_natCast_of_le _ _ hj
    have w := OrderedRing.mul_le_mul_of_nonneg_right l sp
    have w' := OrderedRing.mul_le_mul_of_nonneg_right w (show 0≤(H:K)⁻¹ by grind)
    refine ⟨OrderedRing.mul_nonneg (OrderedRing.mul_nonneg n sp) (by grind),?_⟩
    unfold grid
    grind
  have strict : lip r P*r*(H:K)⁻¹<δ := by
    have w := OrderedRing.mul_lt_mul_of_pos_right hH Hi
    rw [show (H:K)*δ*(H:K)⁻¹=δ by rw [CommSemiring.mul_comm (H:K),mul_assoc,iv,mul_one]] at w; exact w
  have stepDiff (j : Nat) : grid (j+1)-grid j=s*(H:K)⁻¹ := by
    unfold grid
    rw [show ((j+1:Nat):K)=(j:K)+1 by grind]
    grind
  have hpos : ∀ j≤H, 0<eval (grid j) P := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [g0,eval_at_zero,constant]
      exact OrderedRing.zero_lt_one
    | succ j ih =>
      intro hj
      have jh : j≤H := by omega
      have p := ih jh
      have jg := rg j jh
      have ng := rg (j+1) hj
      have pg := gap _ jg.1 jg.2
      have estimate := horner_lip ng.1 jg.1 ng.2 jg.2 P
      rw [stepDiff,show magnitude (s*(H:K)⁻¹)=s*(H:K)⁻¹ from
        if_pos (OrderedRing.mul_nonneg sp (show 0≤(H:K)⁻¹ by grind))] at estimate
      have u := OrderedRing.mul_le_mul_of_nonneg_left sr lp
      have v := OrderedRing.mul_le_mul_of_nonneg_right u (show 0≤(H:K)⁻¹ by grind)
      apply Classical.byContradiction; intro bad
      have q : eval (grid (j+1)) P≤0 := by grind
      have hmag : magnitude (eval (grid (j+1)) P-eval (grid j) P)=
          eval (grid j) P-eval (grid (j+1)) P := by
        unfold magnitude
        rw [if_neg (by grind)]
        grind
      rw [show magnitude (eval (grid j) P)=eval (grid j) P from if_pos (by grind)] at pg
      rw [hmag] at estimate
      grind
  rw [←gH]
  exact hpos H (Nat.le_refl _)

#print axioms positive_of_gap
end SFTDimension.FinitePolynomialSign

import SFTDimension.SeedScaledPerronAlgebra

/-! Polynomial rather than coefficientwise-compressed Perron alignment.
The polynomial representative of the inverse at the Perron root allows
destination-dependent precision even when the ordinary rank grows. -/
namespace SFTDimension.SeedScaledPerron
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open SeriesAdjugate PolynomialEval PerronRootLift PerronMinorBounds PerronMinorStable PerronLift
open PerronInitialShear StableFactorInverse RankFreePerronShear RankFreePerronMinor
open AsymmetricGridRounding WeightFilteredAlgebra
open RankFreePolynomialShear RankFreeCapNorm RankFreeDiscountNorm
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h : Nat} {ρ : K} {r : {x : K // 0≤x}}

theorem left_polynomial_discounted (o : Fin (d+1))
    (F X H : M K (d+1)) (V W J : Fin (d+1) → Fin (d+1) → K)
    (w v : Fin (d+1) → K) (wn : w o=1) (wf : PerronDivision.rowMul w V=fun _=>0)
    (data : MinorData o W J v)
    (fv : MatrixEval ρ F V) (xv : MatrixEval ρ X W) (he : MatrixEval ρ H J)
    (weights : Fin (d+1)→Nat)
    (late : WM (fun _=>0) weights h (sub X F))
    (filtered : WA weights H)
    {a c e : K} (ap : 0≤a) (cp : 0≤c) (ep : 0≤e)
    (wb : RowBound a w) (hb : NormBound r.val c H)
    (eb : NormBound r.val e (sub X F))
    (hb' : RightWeightBound r.val c (fun j=>r.val^weights j) H)
    (eb' : Discount r.val e weights (sub X F)) :
    ∃ L : Unit K (d+1) r, DeepSL h L ∧
      (∃ U T, MatrixEval ρ L.f U ∧ MatrixEval ρ L.g T ∧
        PerronDivision.rowMul w U=v ∧ PerronDivision.rowMul v T=w) ∧
      NormBound r.val (a*e*c) (sub L.f I) ∧
      NormBound r.val (a*e*c) (sub L.g I) ∧
      WM (fun _=>0) weights h (sub L.f I) ∧
      WM (fun _=>0) weights h (sub L.g I) ∧
      Discount r.val (a*e*c) weights (sub L.f I) ∧
      Discount r.val (a*e*c) weights (sub L.g I) := by
  let Q := compose (compose (constantRow o w) (sub X F)) H
  let q : Fin (d+1)→Nat→K := fun j=>if j=o then fun _=>0 else Q o j
  have qp : 0≤a*e*c := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ap ep) cp
  have Qb : NormBound r.val (a*e*c) Q :=
    norm_mul r.property cp (norm_mul r.property ep (constantRow_bound o w ap wb) eb) hb
  have qbound : NormBound r.val (a*e*c) (rowError o q) := by
    apply rowError_bound_sum _ o qp
    intro n
    apply IsPreorder.le_trans _ _ _ _ (Qb n o)
    apply sum_mono
    intro j
    by_cases hj : j=o
    · simp only [q,if_pos hj,SeriesDeterminant.mass_zero]
      exact mass_nonneg r.property _ _
    · simp only [q,if_neg hj]
      exact IsPreorder.le_refl _
  have qzero : q o=fun _=>0 := by simp [q]
  have qlate : ∀ j n,n<h+0+weights j→q j n=0 := by
    intro j n hn
    by_cases hj : j=o
    · simp [q,hj]
    · simp only [q,if_neg hj]
      exact weighted_right (constantRow_destination o w weights late) filtered o j n hn
  have ve : MatrixEval ρ Q (matMul (matMul (fun i j=>if i=o then -w j else 0)
      (fun i j=>W i j-V i j)) J) :=
    ((constantRow_eval o w).mul (xv.sub fv)).mul he
  let E := fun j=>if j=o then 0 else matMul (matMul (fun i j=>if i=o then -w j else 0)
      (fun i j=>W i j-V i j)) J o j
  have qe : ∀ j,Eval ρ (q j) (E j) := by
    intro j
    by_cases hj : j=o
    · simpa only [q,E,if_pos hj] using (Eval.zero (ρ:=ρ) (K:=K))
    · simpa only [q,E,if_neg hj] using ve o j
  have diff : PerronDivision.rowMul (fun j=>v j-w j) W=
      PerronDivision.rowMul (fun j=>-w j) (fun i j=>W i j-V i j) := by
    rw [PerronDivision.row_sub,data.null,PerronDivision.row_neg]
    have z := PerronDivision.row_addMat w (fun i j=>W i j-V i j) V
    have e : (fun i j=>W i j-V i j+V i j)=W := by funext i j; grind
    rw [e,wf] at z
    funext j
    have t := congrFun z j
    grind
  have vd := PerronDivision.minor_inverse_effect o (fun j=>v j-w j) W J
    (by change v o-w o=0; rw [data.normal,wn]; grind) data.inv
  rw [diff] at vd
  have Eeq : ∀ j,E j=v j-w j := by
    intro j
    by_cases hj : j=o
    · subst j; simp only [E,if_pos rfl,data.normal,wn]; grind
    · simp only [E,if_neg hj]
      have t := congrFun vd j
      change matMul (matMul (fun i j=>if i=o then -w j else 0)
        (fun i j=>W i j-V i j)) J o j = _
      simpa only [matMul,PerronDivision.rowMul,if_pos rfl] using t
  have Qcap : Discount r.val (a*e*c) weights Q :=
    right_discount cp (OrderedRing.mul_nonneg ap ep)
      (eb'.left_mul r.property ep (constantRow_bound o w ap wb)) hb'
  have rowCap : Discount r.val (a*e*c) weights (rowError o q) := by
    intro n i j
    unfold rowError
    by_cases hi : i=o
    · simp only [if_pos hi]
      unfold q
      by_cases hj : j=o
      · rw [if_pos hj,SeriesDeterminant.mass_zero]
        exact OrderedRing.mul_nonneg qp (power_nonneg r.property _)
      · rw [if_neg hj]
        exact Qcap n o j
    · simp only [if_neg hi,SeriesDeterminant.mass_zero]
      exact OrderedRing.mul_nonneg qp (power_nonneg r.property _)
  let L := rowUnit o qzero qp qbound
  have ld := rowUnit_deep (h:=h) o qzero qp qbound (fun j n hn=>qlate j n (by omega))
  have dev := rowUnit_dev o qzero qp qbound
  have Fe : MatrixEval ρ L.f (fun i j=>(if i=j then 1 else 0)+(if i=o then E j else 0)) :=
    (MatrixEval.ident (d+1)).add (rowError_eval o E qe)
  have Ge : MatrixEval ρ L.g (fun i j=>(if i=j then 1 else 0)-(if i=o then E j else 0)) :=
    (MatrixEval.ident (d+1)).sub (rowError_eval o E qe)
  refine ⟨L,ld,⟨_,_,Fe,Ge,?_,?_⟩,dev.1,dev.2,?_,?_,?_,?_⟩
  · rw [rowMul_shear]
    funext j
    unfold PerronDivision.shearRow
    rw [wn,Eeq j]
    grind
  · rw [rowMul_revShear]
    funext j
    unfold PerronDivision.shearRow
    dsimp only
    rw [data.normal,Eeq j]
    grind
  · intro i j n hn
    have z := qlate j n hn
    change sub (add I (rowError o q)) I i j n=0
    unfold sub add neg rowError
    split <;> grind
  · intro i j n hn
    have z := qlate j n hn
    change sub (sub I (rowError o q)) I i j n=0
    unfold sub add neg rowError
    split <;> grind

  · have eq : sub L.f I=rowError o q := by
      change sub (add I (rowError o q)) I=rowError o q
      funext i j n; unfold sub add neg; grind
    rwa [eq]
  · have eq : sub L.g I=neg (rowError o q) := by
      change sub (sub I (rowError o q)) I=neg (rowError o q)
      funext i j n; unfold sub add neg; grind
    rw [eq]
    exact rowCap.neg

#print axioms left_polynomial_discounted
end SFTDimension.SeedScaledPerron

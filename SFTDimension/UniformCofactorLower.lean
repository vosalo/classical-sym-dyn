import SFTDimension.MarkedReferenceDeterminant
import SFTDimension.PolynomialEval
import SFTDimension.SeriesDiagonal

/-! Rank-independent lower bound on the actual finite-polynomial
hub cofactor, given the principal diagonal inventory and tail mass. -/
namespace SFTDimension.UniformCofactorLower
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse
open SeriesDeterminant hiding product
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeColumnAlgebra RankFreeReferenceAdjugate
open PolynomialEval
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem product_mul {J : Type} (f g : J→K) (l : List J) :
    product (fun i=>f i*g i) l=product f l*product g l := by
  induction l with
  | nil => simp [product,one_mul]
  | cons i l ih => simp only [product,ih]; grind

/-- The diagonal product cannot approach zero solely by increasing the
number of factors, if the inventory has uniformly finite mass. -/
theorem product_lower (arch : Arch K) (ρ S : K) (_ρp : 0≤ρ) (ρl : ρ<1) (Sp : 0≤S) :
    ∃ C : K, 1≤C ∧ ∀ (J : Type) (z : J→K) (l : List J),
      (∀ i∈l,0≤z i ∧ z i≤ρ) → listMass z l≤S → 1≤C*product (fun i=>1-z i) l := by
  let q := (1-ρ)⁻¹
  have qp0 : 0<(1-ρ) := by grind
  have qp : 0<q := Field.IsOrdered.inv_pos_iff.mpr qp0
  have qn : 0≤q := by grind
  have qe : (1-ρ)*q=1 := Field.mul_inv_cancel (by grind)
  obtain ⟨C,c1,cb⟩ := rank_free_product arch (S*q) (OrderedRing.mul_nonneg Sp qn)
  refine ⟨C,c1,?_⟩
  intro J z l hz hsum
  have a : product (fun i=>1+z i*q) l≤C := cb J (fun i=>z i*q) l
    (fun i hi=>OrderedRing.mul_nonneg (hz i hi).1 qn)
    (by rw [listMass_scale]; exact OrderedRing.mul_le_mul_of_nonneg_right hsum qn)
  have b : 0≤product (fun i=>1-z i) l :=
    product_nonneg l (fun i hi=>by have := (hz i hi).2; grind)
  have c : product (fun _ : J=>(1:K)) l≤product (fun i=>(1+z i*q)*(1-z i)) l := by
    apply product_mono
    · intro i hi; exact OrderedRing.zero_le_one
    · intro i hi
      have zz := hz i hi
      have p := OrderedRing.mul_nonneg zz.1 (show 0≤ρ-z i by grind)
      have pp := OrderedRing.mul_nonneg p qn
      have eq : (1+z i*q)*(1-z i)=1+(z i*(ρ-z i))*q := by
        have e := congrArg (fun x : K=>z i*x) qe
        grind
      rw [eq]; grind
  have one : product (fun _ : J=>(1:K)) l=1 := by
    clear hz hsum a b c
    induction l with
    | nil => rfl
    | cons i l ih => simp [product,ih,one_mul]
  rw [one,product_mul] at c
  exact IsPreorder.le_trans _ _ _ c (OrderedRing.mul_le_mul_of_nonneg_right a b)

/-- Evaluation of the diagonal determinant with actual series multiplication. -/
theorem eval_rowProduct {d : Nat} {ρ : K} (f : Fin d→Nat→K) (z : Fin d→K)
    (ev : ∀ i,Eval ρ (f i) (z i)) : Eval ρ (rowProduct f) (product z (List.finRange d)) := by
  induction d with
  | zero => exact Eval.one
  | succ d ih =>
    have mapprod {J L : Type} (g : L→K) (f : J→L) (l : List J) :
        product g (l.map f)=product (fun i=>g (f i)) l := by
      induction l with
      | nil => rfl
      | cons i l h => simp [product,h]
    rw [rowProduct,List.finRange_succ,product,mapprod]
    exact (ev 0).mul (ih (fun i=>f i.succ) (fun i=>z i.succ) (fun i=>ev i.succ))

theorem abs_eval {ρ r : K} {x : Nat→K} {v B : K}
    (hp : 0≤ρ) (hr : ρ≤r) (ev : Eval ρ x v) (b : ∀ n,mass r x n≤B) : magnitude v≤B := by
  obtain ⟨P,_,eq,bd⟩ := ev.list_mass b
  rw [←eq]
  exact IsPreorder.le_trans _ _ _ (PerronDivision.abs_eval_le ρ r hp hr P) bd

#print axioms product_lower
#print axioms eval_rowProduct
end SFTDimension.UniformCofactorLower

namespace SFTDimension.UniformCofactorLower
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse
open SeriesDeterminant hiding product
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeColumnAlgebra RankFreeReferenceAdjugate
open PolynomialEval
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Uniform strictly positive lower bound for a finite evaluated
perturbation of a principal diagonal inventory. All constants are
chosen before the rank, coefficients and precision. -/
theorem lower (arch : Arch K) (ρ S B : K) (hp : 0≤ρ) (hr : ρ<1)
    (Sp : 0≤S) (Bp : 0≤B) : ∃ C η : K, 1≤C ∧ 0<η ∧
    ∀ (d : Nat) (r : K), ρ≤r → ∀ (F G : M K d) (z : Fin d→K) (v : K),
      (∀ i,0≤z i ∧ z i≤ρ) → sum d z≤S →
      (∀ i j,i≠j → near G i j=fun _=>0) →
      (∀ i,Eval ρ (near G i i) (1-z i)) → Eval ρ (det (near F)) v →
      (∀ n,totalMass r n F+totalMass r n G≤B) →
      (∀ n,totalMass r n (sub F G)≤η) → 1≤(C+C)*v := by
  obtain ⟨C,c1,cb⟩ := product_lower arch ρ S hp hr Sp
  obtain ⟨L,l1,lb⟩ := uniform_near_pair arch B Bp
  have cp : 0<C := by have := OrderedRing.zero_lt_one (R:=K); grind
  have lp : 0<L+L := by have := OrderedRing.zero_lt_one (R:=K); grind
  have pp := OrderedRing.mul_pos cp lp
  let η := (C*(L+L))⁻¹
  have ηp : 0<η := Field.IsOrdered.inv_pos_iff.mpr pp
  have eq : C*(L+L)*η=1 := Field.mul_inv_cancel (by grind)
  refine ⟨C,η,c1,ηp,?_⟩
  intro d r rr F G z v zle zs diag e ev sz tail
  let u := product (fun i=>1-z i) (List.finRange d)
  have du : Eval ρ (det (near G)) u := by
    rw [det_diagonal_eq_product _ diag]
    exact eval_rowProduct _ _ e
  have ub : 1≤C*u := cb (Fin d) z (List.finRange d) (fun i _=>zle i) (by rwa [listMass_finRange])
  have rp : 0≤r := IsPreorder.le_trans _ _ _ hp rr
  have b (n : Nat) : mass r (fun k=>det (near F) k-det (near G) k) n≤η*L := by
    have x := (lb d n r rp F G (sz n)).2.2.2.2.1
    exact IsPreorder.le_trans _ _ _ x (OrderedRing.mul_le_mul_of_nonneg_right (tail n) (by grind))
  have md := abs_eval hp rr (ev.sub du) b
  have diff : u-v≤η*L := by
    unfold magnitude at md
    split at md <;> grind
  have mul := OrderedRing.mul_le_mul_of_nonneg_left diff (by grind : 0≤C)
  grind

#print axioms lower
end SFTDimension.UniformCofactorLower

namespace SFTDimension.UniformCofactorLower
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse
open SeriesDeterminant hiding product
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open RankFreeColumnBounds RankFreeColumnAlgebra RankFreeReferenceAdjugate
open PolynomialEval SeriesAdjugate RankFreeCapNorm
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Apply the uniform finite-series bound to the actual diagonal
cofactor of a presentation. The comparison diagonal P is the
principal-loop model; only its evaluated factors and mass matter. -/
theorem hub_lower (arch : Arch K) (ρ S B : K) (hp : 0≤ρ) (hr : ρ<1)
    (Sp : 0≤S) (Bp : 0≤B) : ∃ C η : K, 1≤C ∧ 0<η ∧
    ∀ (d : Nat) (r : K), ρ≤r → ∀ (A P : M K d) (o : Fin d) (z : Fin d→K) (v : K),
      (∀ i,0≤z i ∧ z i≤ρ) → sum d z≤S →
      (∀ i j,i≠j → P i j=fun _=>0) → (∀ i,Eval ρ (P i i) (z i)) →
      Eval ρ (det (replaceRow (sub I A) o (basis o))) v →
      (∀ n,totalMass r n (neg (hubDelete A o))+totalMass r n (neg P)≤B) →
      (∀ n,totalMass r n (sub (neg (hubDelete A o)) (neg P))≤η) →
      1≤(C+C)*v := by
  obtain ⟨C,η,c1,ηp,cb⟩ := lower arch ρ S B hp hr Sp Bp
  refine ⟨C,η,c1,ηp,?_⟩
  intro d r rr A P o z v zle zs diag e ev sz tail
  apply cb d r rr (neg (hubDelete A o)) (neg P) z v zle zs _ _ _ sz tail
  · intro i j ij
    rw [near_eq_add]
    funext k
    unfold add neg I identity
    rw [if_neg ij,diag i j ij]
    grind
  · intro i
    rw [near_eq_add]
    have he := (Eval.one (K:=K) (ρ:=ρ)).add (e i).neg
    have ex : add I (neg P) i i=fun k=>unit K k+ -(P i i k) := by
      funext k; unfold add neg I identity; rw [if_pos rfl]
    rw [ex]
    have eq : 1 + -(z i)=1-z i := by grind
    rwa [eq] at he
  · rw [near_eq_add]
    change Eval ρ (det (sub I (hubDelete A o))) v
    rwa [RankFreeCapNorm.hub_row_det_delete] at ev

#print axioms hub_lower
end SFTDimension.UniformCofactorLower

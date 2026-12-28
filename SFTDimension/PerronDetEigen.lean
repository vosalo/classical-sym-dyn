import SFTDimension.ComplexPairField
import SFTDimension.PerronPrimitiveGap
import SFTDimension.ScalarDetKernel
import SFTDimension.CappedCommonModel
import SFTDimension.ShortCycleTable

/-! Passing a determinant root to an actual eigenpair over the
verified algebraic complexification of K. The logical presentation
uses the transpose of the adjacency matrix; it is this transposed
matrix whose eigenpair is constructed. -/
namespace SFTDimension.PerronDetEigen
open Lean.Grind Semiring Std Bipartite AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick sum_add)
open BridgeSpectral PerronConeMax PerronPrimitiveGap CommonHubMatching
open CompatibleSupplierRadius ScalarDetKernel PolynomialEval
open ComplexPairField (C real real_add real_mul real_neg real_nat real_int re_add im_add re_mul im_mul re_zero im_zero re_one im_one)
open StableFactorInverse MarkedBorder ReturnPathMass
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d}

def mapS (x : Nat→K) : Nat→C K := fun n=>real (x n)

theorem real_sum (n : Nat) (f : Fin n→K) : real (sum n f)=sum n (fun j=>real (f j)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sum,sum,real_add,ih]

theorem re_sum (n : Nat) (f : Fin n→C K) : (sum n f).re=sum n (fun j=>(f j).re) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sum,re_add,ih,sum]

theorem im_sum (n : Nat) (f : Fin n→C K) : (sum n f).im=sum n (fun j=>(f j).im) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sum,im_add,ih,sum]

theorem map_mul (x y : Nat→K) : mapS (mul x y)=mul (mapS x) (mapS y) := by
  funext n
  unfold mapS mul total
  rw [real_sum]
  apply congrArg (sum (n+1))
  funext j
  rw [real_mul]

theorem map_unit : mapS (unit K)=unit (C K) := by
  funext n; unfold mapS unit; split <;> rfl

theorem map_poly2 (a b : K) : mapS (poly2 a b)=poly2 (real a) (real b) := by
  funext n
  unfold mapS poly2 unit powerTerm
  rw [real_add,real_add,real_mul,real_mul]
  by_cases h:n=0 <;> by_cases q:n=1 <;> by_cases r:n=2 <;> simp only [h,q,r,if_true,if_false] <;> rfl

theorem map_det (F : M K d) : mapS (det F)=det (fun i j=>mapS (F i j)) := by
  induction d with
  | zero=>exact map_unit
  | succ n ih=>
    funext k
    unfold mapS det lap
    rw [real_sum]
    apply congrArg (sum (n+1));funext j
    have e:=ih (minor F j)
    have et:=congrFun (map_mul (F j 0) (det (minor F j))) k
    unfold signed
    by_cases q:j.val%2=0
    · rw [if_pos q,if_pos q]
      change mapS (mul (F j 0) (det (minor F j))) k=_
      rw [et,e];rfl
    · rw [if_neg q,if_neg q,real_neg]
      change -(mapS (mul (F j 0) (det (minor F j))) k)=_
      rw [et,e];rfl

def coeffMatrix (A : Mat d d) (i j : Fin d) (n : Nat) : K :=
    if n=0 then (if i=j then 1 else 0) else if n=1 then -(mult A j i:K) else 0

theorem logical_eq (A : Mat d d) : logicalPresentation (K:=K) (ShortCycleTable.unit A)=coeffMatrix A := by
  funext i j n
  unfold logicalPresentation sub AnalyticMatrix.add AnalyticMatrix.neg I identity fullAdj selectedAdj coeffMatrix
  cases n with
  | zero=>by_cases q:i=j <;> simp [q,unit] <;> grind
  | succ n=>
    cases n with
    | zero=>
      by_cases q:i=j <;> simp [q,unit,ShortCycleTable.unit,Ring.intCast_natCast] <;> grind
    | succ n=>by_cases q:i=j <;> simp [q,unit,ShortCycleTable.unit,Ring.intCast_zero] <;> grind

theorem map_entry_eval (A : Mat d d) (z : C K) (i j : Fin d) :
    Eval z (mapS (coeffMatrix A i j)) ((if i=j then 1 else 0)-z*real (mult A j i:K)) := by
  let P : List (C K) := [if i=j then 1 else 0, -real (mult A j i:K)]
  refine ⟨P,?_,?_⟩
  · funext n
    unfold P mapS coeffMatrix
    cases n with
    | zero=>by_cases q:i=j <;> simp [q,PerronDivision.coeff] <;> rfl
    | succ n=>
      cases n with
      | zero=>simp only [PerronDivision.coeff,Nat.succ_ne_zero,if_false,if_true,real_neg]
      | succ n=>simp [PerronDivision.coeff];rfl
  · simp only [P,PerronDivision.eval,mul_zero,add_zero]
    grind

/-- Root of the coefficientwise mapped actual determinant at z≠0:
there is an eigenpair for the transpose with eigenvalue z⁻¹. -/
theorem root_pair (A : Mat d d) (z : C K) (zn : z≠0)
    (root : Eval z (mapS (det (logicalPresentation (K:=K) (ShortCycleTable.unit A)))) 0) :
    ∃ x y : Fin d→K, (∃j,x j≠0∨y j≠0) ∧
      EigenPair (PerronConeMax.row (tr A)) x y z⁻¹.re z⁻¹.im := by
  let V := fun i j:Fin d=>(if i=j then 1 else 0)-z*real (mult A j i:K)
  have t : Eval z (det (fun i j=>mapS (coeffMatrix A i j))) (valueDet V) :=
    (show MatrixEval z (fun i j=>mapS (coeffMatrix A i j)) V from map_entry_eval A z).det
  rw [logical_eq,map_det] at root
  have zero := t.unique root
  obtain ⟨u,nz,uk⟩:=nonzero_kernel V zero
  let x := fun i=>(u i).re
  let y := fun i=>(u i).im
  have un : ∃j,x j≠0∨y j≠0 := by
    obtain ⟨j,h⟩:=nz
    refine ⟨j,?_⟩
    by_cases q:(u j).re=0
    · exact .inr (fun r=>h (C.ext q r))
    · exact .inl q
  have ux (i : Fin d) : sum d (fun j=>real (mult A j i:K)*u j)=z⁻¹*u i := by
    have e:=uk i
    unfold V at e
    have s : (fun j=>((if i=j then 1 else 0)-z*real (mult A j i:K))*u j)=
        fun j=>(if j=i then u i else 0)+(-z)*(real (mult A j i:K)*u j) := by
      funext j
      by_cases q:j=i
      · subst j;rw [if_pos rfl,if_pos rfl];grind
      · rw [if_neg q,if_neg (Ne.symm q)];grind
    rw [s,sum_add,sum_pick,sum_scalar_mul] at e
    have eq:=Field.mul_inv_cancel zn
    grind
  refine ⟨x,y,un,?_⟩
  constructor <;> intro i
  · rw [row_entry]
    have t:=congrArg C.re (ux i)
    rw [re_sum,re_mul] at t
    simp only [re_mul,real] at t
    have h : (fun j=> (mult (tr A) i j:K)*x j)=(fun j=>(mult A j i:K)*(u j).re - 0*(u j).im) := by
      funext j;rw [mult_tr];dsimp [x];grind
    rw [h];exact t
  · rw [row_entry]
    have t:=congrArg C.im (ux i)
    rw [im_sum,im_mul] at t
    simp only [im_mul,real] at t
    have h : (fun j=> (mult (tr A) i j:K)*y j)=(fun j=>(mult A j i:K)*(u j).im + 0*(u j).re) := by
      funext j;rw [mult_tr];dsimp [y];grind
    rw [h]
    change sum d (fun j=>(mult A j i:K)*(u j).im+0*(u j).re)=_
    rw [CommSemiring.mul_comm z⁻¹.im (u i).re,CommSemiring.mul_comm z⁻¹.re (u i).im] at t ⊢
    grind

#print axioms root_pair
end SFTDimension.PerronDetEigen

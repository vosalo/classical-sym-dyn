import SFTDimension.PerronDetEigen
import SFTDimension.PerronSimpleRoot
import SFTDimension.SimpleRootAdjugate
import SFTDimension.PrimitivePivot

/-! Simplicity of the actual determinant's positive root by one
explicit weighted row replacement, a nonzero evaluated quotient,
and primitive eigenvector uniqueness. This avoids any Jordan
normal form or abstract algebraic multiplicity theorem. -/
namespace SFTDimension.PerronDetMultiplicity
open Lean.Grind Semiring Std Bipartite AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick sum_add)
open BridgeSpectral PerronConeMax PerronPrimitiveGap CommonHubMatching
open CompatibleSupplierRadius PerronSimpleRoot ScalarDetKernel PolynomialEval
open StableFactorInverse MarkedBorder PerronDetEigen SimpleRootAdjugate SeriesAdjugate
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d} {ρ σ : K}

theorem eig_entries (w : Fin d→K) (eig : ∀z,ρ*PerronTraceEval.rowDot w (A z)=PerronTraceEval.rowDot w z) (i : Fin d) :
    ρ*sum d (fun j=>(mult A i j:K)*w j)=w i := by
  have t:=eigen_count w eig 1 i
  rwa [pow_succ,pow_zero,one_mul,RestrictedPowerGap.pow_one_eq] at t

theorem positive_inner (hd : 0<d) (w v : Fin d→K) (wp : ∀i,0<w i) (vp : ∀i,0<v i) :
    0<sum d (fun j=>w j*v j) := by
  have t:=PerronConeMax.term_le_sum (fun j=>w j*v j)
    (fun j=>OrderedRing.mul_nonneg (by have:=wp j;grind) (by have:=vp j;grind)) ⟨0,hd⟩
  have u:=OrderedRing.mul_pos (wp ⟨0,hd⟩) (vp ⟨0,hd⟩)
  grind

/-- The reciprocal roots obtained independently for A and tr A
are identical by positivity of the eigenvector pairing. -/
theorem transpose_same_root (hd : 0<d) (_rp : 0<ρ) (_sp : 0<σ)
    (w v : Fin d→K) (wp : ∀i,0<w i) (vp : ∀i,0<v i)
    (we : ∀z,ρ*PerronTraceEval.rowDot w (A z)=PerronTraceEval.rowDot w z)
    (ve : ∀z,σ*PerronTraceEval.rowDot v (tr A z)=PerronTraceEval.rowDot v z) : ρ=σ := by
  let E:=sum d (fun i=>sum d (fun j=>v i*(mult A i j:K)*w j))
  let C:=sum d (fun i=>v i*w i)
  have e1 : ρ*E=C := by
    unfold E C
    rw [←sum_scalar_mul]
    apply congrArg (sum d);funext i
    rw [show (fun j=>v i*(mult A i j:K)*w j)=fun j=>v i*((mult A i j:K)*w j) from funext (fun j=>by grind),sum_scalar_mul]
    have e:=eig_entries w we i
    grind
  have e2 : σ*E=C := by
    unfold E C
    rw [swap_sum,←sum_scalar_mul]
    apply congrArg (sum d);funext j
    rw [sum_mul_scalar]
    have e:=eig_entries v ve j
    have ex : (fun i=>v i*(mult A i j:K))=fun i=>(mult (tr A) j i:K)*v i := by funext i;rw [mult_tr];grind
    rw [ex]
    grind
  have cp : 0<C := by
    unfold C
    exact positive_inner hd v w vp wp
  have en : E≠0 := by intro q;rw [q,mul_zero] at e1;grind
  have ie := Field.mul_inv_cancel en
  grind

theorem coeff_eval (A : Mat d d) (r : K) (i j : Fin d) :
    Eval r (coeffMatrix A i j) ((if i=j then 1 else 0)-r*(mult A j i:K)) := by
  let P : List K := [if i=j then 1 else 0,-(mult A j i:K)]
  refine ⟨P,?_,?_⟩
  · funext n;unfold P coeffMatrix
    cases n with
    | zero=>rfl
    | succ n=>cases n with |zero=>rfl |succ n=>rfl
  · simp only [P,PerronDivision.eval,mul_zero,add_zero];grind

theorem const_right (x : Nat→K) (a : K) : mul x (const a)=fun n=>x n*a := by
  unfold const
  rw [right_scale,mul_unit]

/-- Weighted row replacement: only the coefficient of the existing
pivot row survives in the determinant. -/
theorem row_combination_det (F : M K d) (p : Fin d) (w : Fin d→K) (wp : 0<w p) :
    rowDet F p (fun j n=>sum d (fun k=>mul (F k j) (const (w k/w p)) n))=det F := by
  rw [rowDet_sum F p d F]
  funext n
  rw [←sum_pick p (det F n)]
  apply congrArg (sum d);funext i
  by_cases q:i=p
  · subst i
    have e : replaceRow F p (F p)=F := by funext j k n;unfold replaceRow;by_cases e:j=p <;> simp [e]
    unfold rowDet
    have eq:w p/w p=1:=by rw [Field.div_eq_mul_inv,Field.mul_inv_cancel (by grind)]
    rw [e,const_right]
    change det F n*(w p/w p)=_
    rw [eq,mul_one,if_pos rfl]
  · have e : rowDet F p (F i)=fun _=>0 := by
      unfold rowDet
      exact det_duplicate _ p i (Ne.symm q) (by rw [replaceRow,if_pos rfl];change F i=if i=p then F i else F i;rw [if_neg q])
    rw [e,zero_left,if_neg q]

/-- The weighted sum of rows of the actual linear presentation is
precisely its Perron factor times a constant row, coefficientwise. -/
theorem row_combination (w : Fin d→K) (_wp : ∀i,0<w i)
    (rp : 0<ρ) (eig : ∀z,ρ*PerronTraceEval.rowDot w (A z)=PerronTraceEval.rowDot w z) (p j : Fin d) :
    (fun n=>sum d (fun k=>mul (coeffMatrix A k j) (const (w k/w p)) n))=
      mul (const (w j/w p)) (poly2 (-ρ⁻¹) 0) := by
  rw [SeriesInverse.comm (const (w j/w p)) _,const_right]
  funext n
  simp only [const_right]
  have e:=eig_entries w eig j
  have ri:ρ*ρ⁻¹=1:=Field.mul_inv_cancel (by grind)
  have ee : sum d (fun k=>(mult A j k:K)*w k)=ρ⁻¹*w j := by grind
  cases n with
  | zero=>
    unfold coeffMatrix poly2 powerTerm unit
    simp only [if_true,Nat.zero_ne_one,if_false,zero_mul,add_zero,one_mul]
    have t : (fun k:Fin d=>(if k=j then (1:K) else 0)*(w k/w p))=fun k=>if k=j then w j/w p else 0 := by
      funext k;by_cases q:k=j <;> simp [q,mul_one,one_mul,zero_mul]
    rw [t,sum_pick];grind
  | succ n=>
    cases n with
    | zero=>
      unfold coeffMatrix poly2 powerTerm unit
      simp only [Nat.succ_ne_zero,if_false,if_true,one_mul,zero_mul,add_zero,AddCommMonoid.zero_add]
      have t : (fun k:Fin d=> -(mult A j k:K)*(w k/w p))=fun k=>((mult A j k:K)*w k)*(-(w p)⁻¹) := by
        funext k;rw [Field.div_eq_mul_inv];grind
      rw [t,sum_mul_scalar,ee,Field.div_eq_mul_inv]
      grind
    | succ n=>
      unfold coeffMatrix poly2 powerTerm unit
      simp only [Nat.succ_ne_zero,if_false,zero_mul,AddCommMonoid.zero_add,mul_zero,add_zero]
      have h : n+1+1≠1 := by omega
      simp only [h,if_false,zero_mul]
      rw [sum_zero _ (fun _=>rfl)]

/-- Existence of a finite determinant quotient with nonzero value at
rho. It is an exact polynomial identity, proving the positive root
has multiplicity one without relying on a factorization oracle. -/
theorem simple_det (prim : Primitive A) (rp : 0<ρ)
    (w v : Fin d→K) (wp : ∀i,0<w i) (vp : ∀i,0<v i)
    (we : ∀z,ρ*PerronTraceEval.rowDot w (A z)=PerronTraceEval.rowDot w z)
    (ve : ∀z,ρ*PerronTraceEval.rowDot v (tr A z)=PerronTraceEval.rowDot v z) :
    ∃ f c,det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f ∧
      Eval ρ f c ∧ c≠0 := by
  let p : Fin d:=⟨0,prim.1⟩
  let F:=coeffMatrix (K:=K) A
  let row0 : Fin d→Nat→K:=fun j=>const (w j/w p)
  let G:=replaceRow F p row0
  let H := fun i j=>if i=p then w j/w p else (if i=j then 1 else 0)-ρ*(mult A j i:K)
  have ev : MatrixEval ρ G H := by
    intro i j
    unfold G H replaceRow
    by_cases q:i=p
    · rw [if_pos q,if_pos q]; exact const_eval _
    · rw [if_neg q,if_neg q];exact coeff_eval A ρ i j
  have eq : det F=normalized ρ (det G) := by
    have t:=row_combination_det F p w (wp p)
    have t' : (fun j n=>sum d (fun k=>mul (F k j) (const (w k/w p)) n))=
      fun j n=>mul (row0 j) (poly2 (-ρ⁻¹) 0) n := by
      funext j; exact row_combination w wp rp we p j
    rw [t'] at t
    have law:=rowDet_linear F p (fun _ _=>0) row0 (poly2 (-ρ⁻¹) 0)
    simp only [AddCommMonoid.zero_add,rowDet_zero] at law
    rw [t] at law
    rw [normalized_eq (show ρ≠0 by grind),SeriesInverse.comm]
    exact law
  have nz : valueDet H≠0 := by
    intro zero
    obtain ⟨x,xn,hx⟩:=nonzero_kernel H zero
    let L := fun i=>sum d (fun j=> ((if i=j then 1 else 0)-ρ*(mult A j i:K))*x j)
    have lp (i : Fin d) (ne : i≠p) : L i=0 := by
      have e:=hx i
      unfold H at e
      simpa only [if_neg ne] using e
    have dot : sum d (fun i=>w i*L i)=0 := by
      unfold L
      simp only [←sum_scalar_mul]
      rw [swap_sum]
      apply sum_zero
      intro j
      rw [show (fun i=>w i*(((if i=j then 1 else 0)-ρ*(mult A j i:K))*x j))=
        fun i=>(if i=j then w j*x j else 0)+(-ρ)*((mult A j i:K)*w i)*x j by
        funext i;by_cases q:i=j <;> simp only [q,if_true,if_false] <;> grind,
        sum_add,sum_pick,sum_mul_scalar,sum_scalar_mul]
      have e:=eig_entries w we j
      grind
    have l0 : ∀i,L i=0 := by
      intro i
      by_cases q:i=p
      · subst i
        have e : (fun i=>w i*L i)=fun i=>if i=p then w p*L p else 0 := by
          funext i;by_cases q:i=p
          · subst i;rw [if_pos rfl]
          · rw [if_neg q,lp i q,mul_zero]
        rw [e,sum_pick] at dot
        have iv:w p*(w p)⁻¹=1:=Field.mul_inv_cancel (by have :=wp p;grind)
        grind
      · exact lp i q
    have normE (i : Fin d) : ρ*PerronConeMax.row (tr A) x i=x i := by
      have e:=l0 i
      unfold L at e
      rw [show (fun j=>((if i=j then 1 else 0)-ρ*(mult A j i:K))*x j)=
        fun j=>(if j=i then x i else 0)+(-ρ)*((mult A j i:K)*x j) by
        funext j;by_cases q:j=i
        · subst j;rw [if_pos rfl,if_pos rfl];grind
        · rw [if_neg q,if_neg (Ne.symm q)];grind,sum_add,sum_pick,sum_scalar_mul] at e
      rw [row_entry]
      have h : (fun j=>(mult (tr A) i j:K)*x j)=fun j=>(mult A j i:K)*x j := by funext j;rw [mult_tr]
      rw [h];grind
    have ep : EigenPair (PerronConeMax.row (tr A)) x (fun _=>0) ρ⁻¹ 0 := by
      constructor <;> intro i
      · rw [mul_zero];have t:=normE i;have iv : ρ*ρ⁻¹=1:=Field.mul_inv_cancel (by grind);grind
      · rw [Lin.zero];grind
    obtain ⟨j,jp⟩:=xn
    have prim' := CommonHubPivotPreparation.transpose_primitive prim
    rcases actual_gap prim' rp v vp ve ep ⟨j,.inl jp⟩ with sm|bad
    · have eq:ρ*ρ⁻¹=1:=Field.mul_inv_cancel (by grind)
      have q:ρ*ρ*(ρ⁻¹*ρ⁻¹+0*0)=1 := by
        calc
          _=(ρ*ρ⁻¹)*(ρ*ρ⁻¹) := by grind
          _=1 := by rw [eq,mul_one]
      rw [q] at sm;grind
    · obtain ⟨_,_,a,b,cv⟩:=bad
      have an : a≠0 := by intro h;have e:=(cv j).1;rw [h,zero_mul] at e;exact jp e
      have e:=hx p
      unfold H at e
      simp only [if_pos rfl,if_true] at e
      have t : (fun j=>w j/w p*x j)=fun j=>(a*(w p)⁻¹)*(w j*v j) := by
        funext j;rw [(cv j).1,Field.div_eq_mul_inv];grind
      rw [t,sum_scalar_mul] at e
      have pos:=positive_inner prim.1 w v wp vp
      have qi : w p*(w p)⁻¹=1 := Field.mul_inv_cancel (by have :=wp p;grind)
      have si : sum d (fun j=>w j*v j)*(sum d (fun j=>w j*v j))⁻¹=1:=Field.mul_inv_cancel (by grind)
      grind
  rw [logical_eq]
  exact ⟨_,_,eq,ev.det,nz⟩

#print axioms transpose_same_root
#print axioms simple_det
end SFTDimension.PerronDetMultiplicity

import SFTDimension.PerronCauchyEigen
import SFTDimension.PrimitivePivot
import SFTDimension.PerronRawFactors
import SFTDimension.CauchyRatOrderWrappers

/-! Descend the primitive positive-power eigenvector to time one. -/
namespace SFTDimension.PerronPowerDescent
open Lean.Grind Semiring Std AnalyticMatrix
open Bipartite (mult)
open IntegralRounding (sum)
open PerronConeMax PerronTraceEval CompatibleSupplierRadius
open BridgeSpectral BridgeSpectral.Lin
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {d : Nat} {A : Mat d d}

def matrixBounds (A : Mat d d) (o : Fin d) (strict : ∀ i j,0<mult A i j) :
    PerronRatioCauchy.PositiveMatrix d where
  o := o
  C := fun i j=>(mult A i j:Rat)
  a := 1
  b := sum d (fun i=>sum d (fun j=>(mult A i j:Rat)))
  ap := by grind
  bounds i j:=by
    constructor
    · have h : 1≤mult A i j := by have := strict i j;omega
      exact Rat.natCast_le_natCast.mpr h
    · have l:=term_le_sum (fun j=>(mult A i j:Rat))
        (fun j=>OrderedRing.natCast_nonneg) j
      have m:=term_le_sum (fun i=>sum d (fun j=>(mult A i j:Rat)))
        (fun i=>sum_nonneg _ (fun j=>OrderedRing.natCast_nonneg)) i
      exact Rat.le_trans l m

/-- Positive power in the *literal original stationary clock*. No
ordered-ring wrappers on the rational Cauchy class are needed here. -/
theorem cauchy_power_strict (prim : Primitive A) :
    ∃ (p : Nat) (mu : CauchyRatDraft.K) (y : Fin d→CauchyRatDraft.K),
      0<p ∧ (∀ i j,0<mult (A.pow p) i j) ∧ CauchyRatDraft.positive mu ∧ (∀ i,CauchyRatDraft.positive (y i)) ∧
      sum d y=1 ∧ ∀ i,sum d (fun j=>(mult (A.pow p) i j:CauchyRatDraft.K)*y j)=mu*y i := by
  obtain ⟨p,pp,apos⟩:=BridgeGrowth.powers_positive prim
  let M := matrixBounds (A.pow p) ⟨0,prim.1⟩ (apos p (by omega))
  obtain ⟨mu,y,mup,yp,ys,eq⟩:=M.exact_eigen
  exact ⟨p,mu,y,pp,apos p (by omega),mup,yp,ys,eq⟩

theorem cauchy_power (prim : Primitive A) :
    ∃ (p : Nat) (mu : CauchyRatDraft.K) (y : Fin d→CauchyRatDraft.K),
      0<p ∧ CauchyRatDraft.positive mu ∧ (∀ i,CauchyRatDraft.positive (y i)) ∧
      sum d y=1 ∧ ∀ i,sum d (fun j=>(mult (A.pow p) i j:CauchyRatDraft.K)*y j)=mu*y i := by
  obtain ⟨p,mu,y,pp,_,mup,yp,ys,eq⟩:=cauchy_power_strict prim
  exact ⟨p,mu,y,pp,mup,yp,ys,eq⟩

section Ordered
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Every vector in the eigenspace of the exhibited positive eigenvector
of a strictly positive matrix is a scalar multiple of it. One obtains
a nonnegative defect with a zero coordinate by a max ratio. If the
defect is nonzero, strict positivity of row action contradicts the
eigenrelation at that zero coordinate. -/
theorem positive_line {B : Mat d d} (hd : 0<d) (strict : ∀ i j,0<mult B i j)
    {mu : K} {y z : Fin d→K} (yp : ∀ i,0<y i)
    (ey : row B y=fun i=>mu*y i) (ez : row B z=fun i=>mu*z i) :
    ∃ t : K,z=fun i=>t*y i := by
  let r := fun j=>z j/y j
  obtain ⟨i,im⟩ := finite_max r ⟨0,hd⟩
  let t:=r i
  let v:=fun j=>t*y j-z j
  have vn (j : Fin d) : 0≤v j := by
    have e:=OrderedRing.mul_le_mul_of_nonneg_right (im j) (show 0≤y j by have := yp j;grind)
    change (z j/y j)*y j≤t*y j at e
    rw [Field.div_mul_cancel (by have :=yp j;grind)] at e
    dsimp [v]
    grind
  have vi : v i=0 := by
    dsimp [v,t,r]
    rw [Field.div_mul_cancel (by have :=yp i;grind),AddCommGroup.sub_self]
  have ve : row B v=fun j=>mu*v j := by
    unfold v
    funext j
    rw [(row (K:=K) B).sub,(row (K:=K) B).scale,ey,ez]
    grind
  refine ⟨t,funext (fun j=>?_ )⟩
  by_cases q:v j=0
  · dsimp [v] at q;grind
  · have vp : 0<v j := by have := vn j;grind
    have h:=row_strict B strict v vn ⟨j,vp⟩ i
    rw [ve] at h
    change 0<mu*v i at h
    rw [vi,mul_zero] at h
    grind

/-- Time-one descent needs no a priori assertion that every row of A
is nonzero, and no spectral fact about roots of unity. Nonnegativity
of A and nonvanishing of its exhibited positive power suffice. -/
theorem time_one (prim : Primitive A) {p : Nat} (pp : 0<p)
    (strict : ∀ i j,0<mult (A.pow p) i j)
    {mu : K} (mup : 0<mu) {y : Fin d→K} (yp : ∀ i,0<y i)
    (eig : row (A.pow p) y=fun i=>mu*y i) :
    ∃ t : K,0<t ∧ row A y=fun i=>t*y i := by
  have commute : row (A.pow p) (row A y)=row A (row (A.pow p) y) := by
    rw [←row_pow,power_comm,row_pow]
  have ez : row (A.pow p) (row A y)=fun i=>mu*row A y i := by
    rw [commute,eig]
    funext i; exact (row (K:=K) A).scale _ _ _
  obtain ⟨t,eq⟩:=positive_line prim.1 strict yp eig ez
  let i : Fin d := ⟨0,prim.1⟩
  have zn := row_nonneg A y (fun j=>by have :=yp j;grind) i
  rw [eq] at zn
  have tn : 0≤t := by
    by_cases h:0≤t
    · exact h
    · have k := OrderedRing.mul_lt_mul_of_pos_right (show t<0 by grind) (yp i)
      rw [zero_mul] at k
      grind
  have tz : t≠0 := by
    intro ht
    have hzero : row A y=fun _=>0 := by rw [eq,ht];simp only [zero_mul]
    have z := eig_zero_power (row A) hzero p pp
    rw [row_pow,eig] at z
    have zi := congrFun z i
    have pos := OrderedRing.mul_pos mup (yp i)
    grind
  exact ⟨t,by grind,eq⟩

/-- Pair the left/right rows at the original clocks to identify the
two time-one eigenvalues; no characteristic polynomial argument. -/
theorem paired_root (o : Fin d) {lambda mu : K} {y v : Fin d→K}
    (yp : ∀ i,0<y i) (vp : ∀ i,0<v i)
    (ey : row A y=fun i=>lambda*y i)
    (ev : row (CommonHubMatching.tr A) v=fun i=>mu*v i) : lambda=mu := by
  let dot := sum d (fun i=>v i*y i)
  have dp : 0<dot := by
    have t:=term_le_sum (fun i=>v i*y i) (fun i=>OrderedRing.mul_nonneg (by have :=vp i;grind) (by have :=yp i;grind)) o
    have pos:=OrderedRing.mul_pos (vp o) (yp o)
    dsimp [dot];grind
  have eq : sum d (fun i=>v i*row A y i)=
      sum d (fun j=>row (CommonHubMatching.tr A) v j*y j) := by
    simp only [row_entry,CommonHubMatching.mult_tr,←sum_scalar_mul,←sum_mul_scalar]
    rw [PerronDivision.sum_swap]
    apply congrArg (sum d)
    funext j
    apply congrArg (sum d)
    funext i
    grind
  rw [ey,ev] at eq
  have a : (fun i=>v i*(lambda*y i))=(fun i=>lambda*(v i*y i)) := by funext i;grind
  have b : (fun i=>mu*v i*y i)=(fun i=>mu*(v i*y i)) := by funext i;grind
  rw [a,b,sum_scalar_mul,sum_scalar_mul] at eq
  change lambda*dot=mu*dot at eq
  have nz : dot≠0 := by grind
  have t:=Field.mul_inv_cancel nz
  grind

#print axioms positive_line
#print axioms time_one
#print axioms paired_root
end Ordered

open CauchyRatDraft (K lt_iff_positive)

theorem cauchy_eigen (prim : Primitive A) :
    ∃ (lam : K) (y : Fin d→K), 0<lam ∧ (∀ i,0<y i) ∧ sum d y=1 ∧
      row A y=fun i=>lam*y i := by
  obtain ⟨p,mu,y,pp,strict,mup,yp,ys,eq⟩ := cauchy_power_strict prim
  have pos (i) := (lt_iff_positive _).mpr (yp i)
  have e : row (A.pow p) y=fun i=>mu*y i := by
    funext i; rw [row_entry]; exact eq i
  obtain ⟨lam,lp,ey⟩ := time_one prim pp strict ((lt_iff_positive _).mpr mup) pos e
  exact ⟨lam,y,lp,pos,ys,ey⟩

/-- A positive eigenvector bounds every feasible scalar. Use the
maximum coordinate ratio, including when some trial coordinates vanish. -/
theorem cone_bound {L : Type} [Field L] [LE L] [LT L] [IsLinearOrder L]
    [LawfulOrderLT L] [OrderedRing L] [DecidableLE L]
    {lam mu : L} {y : Fin d→L} (yp : ∀ i,0<y i)
    (eig : row A y=fun i=>lam*y i)
    (feasible : PerronConeBox.Bounded A mu) : mu≤lam := by
  obtain ⟨x,hx,ineq⟩ := feasible
  obtain ⟨j,hj⟩ := PerronConeBox.nonzero_of_simplex hx
  let r := fun j=>x j/y j
  obtain ⟨i,im⟩ := finite_max r j
  let t:=r i
  have dom (k : Fin d) : x k ≤ t*y k := by
    have e:=OrderedRing.mul_le_mul_of_nonneg_right (im k) (show 0≤y k by have := yp k;grind)
    change (x k/y k)*y k≤t*y k at e
    rw [Field.div_mul_cancel (by have :=yp k;grind)] at e
    exact e
  have eq : t*y i=x i := Field.div_mul_cancel (by have :=yp i;grind)
  have pt : 0<t := by
    have b := dom j
    by_cases h : 0<t
    · exact h
    · have h' := OrderedRing.mul_le_mul_of_nonneg_right (show t≤0 by grind)
        (show 0≤y j by have := yp j;grind)
      rw [zero_mul] at h'
      grind
  have px : 0<x i := eq ▸ OrderedRing.mul_pos pt (yp i)
  have b := row_nonneg A (fun k=>t*y k-x k) (fun k=>by have :=dom k;grind) i
  rw [(row (K:=L) A).sub,(row (K:=L) A).scale,eig] at b
  have u := ineq i
  have mx : mu*x i≤lam*x i := by
    have e : t*(lam*y i)=lam*x i := by rw [←eq]; grind
    grind
  by_cases z : mu≤lam
  · exact z
  · have := OrderedRing.mul_lt_mul_of_pos_right (show lam<mu by grind) px
    grind

theorem cone : PerronRawFactors.ConeAttainment K := by
  intro d A prim _ _ _
  obtain ⟨lam,y,lp,yp,ys,ey⟩ := cauchy_eigen prim
  refine ⟨lam,by grind,⟨y,⟨fun i=>by have :=yp i;grind,ys⟩,?_⟩,fun _ _ _ a=>cone_bound yp ey a⟩
  intro i
  rw [ey]; exact le_refl _

#print axioms cauchy_eigen
#print axioms cone
end SFTDimension.PerronPowerDescent

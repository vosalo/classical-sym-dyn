import SFTDimension.CompatibleSupplierRadius

/-!
Perron existence reduces to attainment of a bounded finite-dimensional
cone maximum. No fixed-point theorem is needed. The only omitted
existence step is compactness (over an appropriate scalar field).
The maximizing vector need not initially be strictly positive.
-/
namespace SFTDimension.PerronConeMax
open Lean.Grind Semiring Std Bipartite AnalyticMatrix
open IntegralRounding (sum sum_zero sum_pick sum_add power_nonneg)
open BridgeSpectral BridgeSpectral.Lin PerronTraceEval
open CommonHubMatching CompatibleSupplierRadius
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d}

/-- Ordinary adjacency acting on column values, as a scalar extension
of the transpose in the project's integer-row convention. -/
def row (A : Mat d d) : Lin K d d := extend (CommonHubMatching.tr A)

theorem row_entry (A : Mat d d) (x : Fin d→K) (i : Fin d) :
    row A x i=sum d (fun j=>(mult A i j:K)*x j) := by
  unfold row extend
  dsimp only
  apply congrArg (sum d)
  funext j
  rw [int_mult_cast (CommonHubMatching.tr A),mult_tr]
  grind

theorem row_pow (A : Mat d d) (p : Nat) :
    (row (K:=K) A).pow p=row (A.pow p) := by
  apply BridgeSpectral.eq_on_units
  intro i
  unfold row
  rw [extend_pow,CommonHubMatching.tr_pow,extend_embed]

theorem sum_nonneg (f : Fin d→K) (hn : ∀j,0≤f j) : 0≤sum d f :=
  RankFreeEntryDet.sum_nonneg f hn

theorem term_le_sum (f : Fin d→K) (hn : ∀j,0≤f j) (i : Fin d) :
    f i≤sum d f := by
  rw [←sum_pick i (f i)]
  apply SeriesInverse.sum_mono
  intro j
  by_cases e : j=i
  · subst j; rw [if_pos rfl]; exact IsPreorder.le_refl _
  · rw [if_neg e]; exact hn j

theorem row_nonneg (A : Mat d d) (x : Fin d→K) (hn : ∀j,0≤x j) (i : Fin d) :
    0≤row A x i := by
  rw [row_entry]
  exact sum_nonneg _ (fun j=>OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (hn j))

theorem row_strict (A : Mat d d) (ap : ∀i j,0<mult A i j)
    (x : Fin d→K) (hn : ∀j,0≤x j) (hx : ∃j,0<x j) (i : Fin d) :
    0<row A x i := by
  obtain ⟨j,hj⟩:=hx
  rw [row_entry]
  have v := term_le_sum (fun j=>(mult A i j:K)*x j)
    (fun j=>OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (hn j)) j
  have p := OrderedRing.mul_pos (posNat (K:=K) (ap i j)) hj
  grind

def Feasible (A : Mat d d) (lam : K) : Prop :=
  ∃ x : Fin d→K,(∀ j,0≤x j) ∧ (∃ j,0<x j) ∧ ∀ j,lam*x j≤row A x j

def Maximum (A : Mat d d) (lam : K) : Prop :=
  Feasible A lam ∧ ∀ μ,Feasible A μ→μ≤lam

theorem power_comm (L : Lin K d d) (p : Nat) (x : Fin d→K) :
    L.pow p (L x)=L (L.pow p x) := by
  rw [←show L.pow 1 x=L x from rfl,←Lin.pow_add,show 1+p=p+1 by omega,Lin.pow_succ]

theorem eig_zero_power (L : Lin K d d) {x : Fin d→K}
    (h : L x=fun _=>0) (p : Nat) (hp : 0<p) :
    L.pow p x=fun _=>0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  rw [Nat.succ_eq_add_one,show k+1=1+k by omega,Lin.pow_add,show L.pow 1 x=L x from rfl,h,Lin.zero]

/-- At every maximum of the one-sided eigenvector inequalities a
positive power smooths the maximizing vector into a strictly positive
eigenvector. If an inequality was strict beforehand, after smoothing
all become strict, contradicting maximality by a finite positive
increment of the feasible eigenvalue. -/
theorem eigen_of_max (prim : Primitive A) {lam : K} (h : Maximum A lam) :
    0<lam ∧ ∃ w : Fin d→K,(∀i,0<w i) ∧ row A w=fun i=>lam*w i := by
  obtain ⟨v,vn,vp,ineq⟩:=h.1
  obtain ⟨p,pp,apos⟩:=BridgeGrowth.powers_positive prim
  let L : Lin K d d:=row A
  let w := L.pow p v
  have wp (i : Fin d) : 0<w i := by
    change 0<(row A).pow p v i
    rw [row_pow]
    exact row_strict _ (apos p (by omega)) _ vn vp i
  let z := fun j=>L v j-lam*v j
  have zn (i : Fin d) : 0≤z i := by have t:=ineq i; dsimp [z,L];grind
  have ez (i : Fin d) : L.pow p z i=L w i-lam*w i := by
    change L.pow p (fun j=>L v j-lam*v j) i=_
    rw [(L.pow p).sub,(L.pow p).scale,power_comm]
  have allz : ∀i,z i=0 := by
    intro i
    by_cases q:z i=0
    · exact q
    have zp : ∃ j,0<z j := ⟨i,by have := zn i;grind⟩
    have ep (j : Fin d) : 0<L w j-lam*w j := by
      rw [←ez]
      change 0<(row A).pow p z j
      rw [row_pow]
      exact row_strict _ (apos p (by omega)) _ zn zp j
    let r := fun j=>(L w j-lam*w j)/w j
    obtain ⟨j,jm⟩:=finite_min r i
    have rpos : 0<r j := div_pos (ep j) (wp j)
    have f : Feasible A (lam+r j) := by
      refine ⟨w,fun j=>by have :=wp j;grind,⟨j,wp j⟩,?_⟩
      intro k
      have c := OrderedRing.mul_le_mul_of_nonneg_right (jm k) (show 0≤w k by have := wp k;grind)
      change r j*w k≤((L w k-lam*w k)/w k)*w k at c
      rw [Field.div_mul_cancel (by have :=wp k;grind)] at c
      change (lam+r j)*w k≤L w k
      grind
    have := h.2 _ f
    grind
  have eig : L w=fun i=>lam*w i := by
    funext j
    have v := ez j
    rw [show z=fun _=>0 from funext allz,Lin.zero] at v
    grind
  have ln : 0≤lam := by
    apply h.2
    exact ⟨v,vn,vp,fun j=>by rw [zero_mul]; exact row_nonneg A v vn j⟩
  have lp : 0<lam := by
    by_cases q:lam=0
    · have hzero : L w=fun _=>0 := by rw [eig,q];simp only [zero_mul]
      have hp0 := eig_zero_power L hzero p pp
      let i : Fin d := ⟨0,prim.1⟩
      have t : 0<L.pow p w i := by
        change 0<(row A).pow p w i
        rw [row_pow]
        exact row_strict _ (apos p (by omega)) _ (fun j=>by have := wp j;grind) ⟨i,wp i⟩ i
      rw [hp0] at t
      grind
    · grind
  exact ⟨lp,w,wp,eig⟩

private theorem dot_neg (w : Fin d→K) (x : Vec d) :
    rowDot w (fun i=>-x i)= -rowDot w x := by
  have e := dot_add w x (fun i=>-x i)
  rw [show (fun i=>x i+-x i)=(fun _=>0) by funext i;omega,dot_zero] at e
  grind

/-- Conversion to the precise reciprocal-time eigenrow consumed by
the prepared comparison compiler. -/
theorem reciprocal_eigen (w : Fin d→K) {lam : K} (lp : 0<lam)
    (eig : row A w=fun i=>lam*w i) :
    0<lam⁻¹ ∧ ∀ x,lam⁻¹*rowDot w (A x)=rowDot w x := by
  refine ⟨Field.IsOrdered.inv_pos_iff.mpr lp,?_⟩
  apply vec_ind (P:=fun x=>lam⁻¹*rowDot w (A x)=rowDot w x)
  · rw [A.zero,dot_zero,mul_zero]
  · intro j
    have e := congrFun eig j
    rw [row_entry] at e
    unfold rowDot
    rw [show (fun i=>w i*(A (unitVec j) i:K))=(fun i=>(mult A j i:K)*w i) by
      funext i; rw [int_mult_cast]; grind]
    rw [e]
    have eq : lam⁻¹*lam=1 := by rw [CommSemiring.mul_comm,Field.mul_inv_cancel (by grind)]
    rw [←mul_assoc,eq,one_mul]
    exact (dot_unit w j).symm
  · intro x y hx hy
    rw [show A (fun j=>x j+y j)=fun j=>A x j+A y j from funext (A.add x y),dot_add,dot_add,left_distrib,hx,hy]
  · intro x hx
    rw [show A (fun j=>-x j)=fun j=>-A x j from funext (A.neg x),dot_neg,dot_neg,Ring.mul_neg,hx]

/-- The precise outstanding analytic input for the positive eigenrow
can be a maximum principle for a finite set of inequalities. -/
theorem positive_eigen (prim : Primitive A) (attains : ∃ lam : K,Maximum A lam) :
    ∃ (ρ : K) (w : Fin d→K),0<ρ ∧ (∀i,0<w i) ∧
      ∀x,ρ*rowDot w (A x)=rowDot w x := by
  obtain ⟨lam,h⟩:=attains
  obtain ⟨lp,w,wp,e⟩:=eigen_of_max prim h
  obtain ⟨rp,x⟩:=reciprocal_eigen w lp e
  exact ⟨lam⁻¹,w,rp,wp,x⟩

#print axioms positive_eigen
end SFTDimension.PerronConeMax

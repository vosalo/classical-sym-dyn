import SFTDimension.PerronSquareGap

/-! Dominance of the Perron eigenvalue: normalized complex-pair
roots of any primitive matrix with a positive Perron row have
squared modulus strictly less than one unless they equal one. -/
namespace SFTDimension.PerronPrimitiveGap
open Lean.Grind Semiring Std Bipartite AnalyticMatrix
open IntegralRounding (sum sum_zero sum_pick sum_add power_nonneg)
open BridgeSpectral PerronTraceEval PerronConeMax
open CommonHubMatching CompatibleSupplierRadius PerronSquareGap
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : Mat d d} {ρ : K}

def pairPow (a b : K) : Nat→K×K
  | 0=>(1,0)
  | n+1=>(a*(pairPow a b n).1-b*(pairPow a b n).2,
          b*(pairPow a b n).1+a*(pairPow a b n).2)

theorem pairPow_sq (a b : K) (n : Nat) :
    sq (pairPow a b n).1 (pairPow a b n).2=(sq a b)^n := by
  induction n with
  | zero=>unfold pairPow sq;rw [pow_zero,mul_one,zero_mul,add_zero]
  | succ n ih=> rw [pairPow,sq_mul,ih,pow_succ,CommSemiring.mul_comm]

def EigenPair (L : Lin K d d) (x y : Fin d→K) (a b : K) : Prop :=
    (∀i,L x i=a*x i-b*y i) ∧ (∀i,L y i=b*x i+a*y i)

theorem eigen_pair_pow (L : Lin K d d) (x y : Fin d→K) (a b : K)
    (eig : EigenPair L x y a b) (p : Nat) :
    EigenPair (L.pow p) x y (pairPow a b p).1 (pairPow a b p).2 := by
  induction p with
  | zero=>constructor <;> intro i <;> simp only [pairPow,Lin.pow_zero,one_mul,zero_mul] <;> grind
  | succ n ih=>
    obtain ⟨hx,hy⟩:=ih
    constructor <;> intro i <;> rw [pairPow,Lin.pow_succ]
    · rw [show L.pow n x=fun j=>(pairPow a b n).1*x j-(pairPow a b n).2*y j from funext hx,L.sub,L.scale,L.scale,eig.1,eig.2]
      grind
    · rw [show L.pow n y=fun j=>(pairPow a b n).2*x j+(pairPow a b n).1*y j from funext hy,L.add,L.scale,L.scale,eig.1,eig.2]
      grind

/-- Conjugate ρA by diagonal multiplication by the positive Perron
vector, in column convention. -/
def normalizedOp (A : Mat d d) (ρ : K) (w : Fin d→K) : Lin K d d where
  act x i:=ρ*PerronConeMax.row A (fun j=>w j*x j) i*(w i)⁻¹
  add x y i:=by
    rw [show (fun j=>w j*(x j+y j))=fun j=>w j*x j+w j*y j from funext (fun j=>by grind),(PerronConeMax.row A).add]
    grind
  scale c x i:=by
    rw [show (fun j=>w j*(c*x j))=fun j=>c*(w j*x j) from funext (fun j=>by grind),(PerronConeMax.row A).scale]
    grind

theorem norm_pow (w : Fin d→K) (wp : ∀j,0<w j) (x : Fin d→K) (p : Nat) (i : Fin d) :
    (normalizedOp A ρ w).pow p x i=ρ^p*PerronConeMax.row (A.pow p) (fun j=>w j*x j) i*(w i)⁻¹ := by
  induction p generalizing i with
  | zero=>
    rw [←row_pow,Lin.pow_zero,Lin.pow_zero,pow_zero,one_mul]
    have v:w i*(w i)⁻¹=1 := Field.mul_inv_cancel (by have :=wp i;grind)
    grind
  | succ n ih=>
    rw [Lin.pow_succ]
    change ρ*PerronConeMax.row A (fun j=>w j*((normalizedOp A ρ w).pow n x j)) i*(w i)⁻¹=_
    rw [show (fun j=>w j*((normalizedOp A ρ w).pow n x j))=
      fun j=>ρ^n*PerronConeMax.row (A.pow n) (fun k=>w k*x k) j from funext (fun j=>by
        rw [ih];have v:w j*(w j)⁻¹=1 := Field.mul_inv_cancel (by have :=wp j;grind);grind),
      (PerronConeMax.row A).scale,←row_pow,←Lin.pow_succ,row_pow,pow_succ]
    grind

def weights (A : Mat d d) (ρ : K) (w : Fin d→K) (p : Nat) (i j : Fin d) : K :=
    ρ^p*(mult (A.pow p) i j:K)*w j*(w i)⁻¹

theorem norm_pow_entries (w : Fin d→K) (wp : ∀j,0<w j) (x : Fin d→K) (p : Nat) (i : Fin d) :
    (normalizedOp A ρ w).pow p x i=sum d (fun j=>weights A ρ w p i j*x j) := by
  rw [norm_pow w wp,row_entry,←sum_scalar_mul,←sum_mul_scalar]
  apply congrArg (sum d)
  funext j
  unfold weights
  grind

theorem weights_rowsum (w : Fin d→K) (wp : ∀j,0<w j)
    (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x) (p : Nat) (i : Fin d) :
    sum d (weights A ρ w p i)=1 := by
  have t:=norm_pow_entries (A:=A) (ρ:=ρ) w wp (fun _=>1) p i
  simp only [mul_one] at t
  rw [←t,norm_pow w wp]
  simp only [mul_one]
  rw [row_entry,eigen_count w eig]
  exact Field.mul_inv_cancel (by have :=wp i;grind)

theorem constant_eigen (w : Fin d→K) (wp : ∀j,0<w j)
    (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    {x y : Fin d→K} {a b : K} (ep : EigenPair (normalizedOp A ρ w) x y a b)
    (nonzero : ∃j,x j≠0∨y j≠0) (constant : ∀j,x j=(x (Classical.choose nonzero)) ∧ y j=(y (Classical.choose nonzero))) :
    a=1∧b=0 := by
  let j := Classical.choose nonzero
  have hx : normalizedOp A ρ w x j = x j := by
    change (normalizedOp A ρ w).pow 1 x j=_
    rw [norm_pow_entries w wp,show (fun k=>weights A ρ w 1 j k*x k)=fun k=>weights A ρ w 1 j k*x j by
      funext k;rw [(constant k).1],sum_mul_scalar,weights_rowsum w wp eig,one_mul]
  have hy : normalizedOp A ρ w y j = y j := by
    change (normalizedOp A ρ w).pow 1 y j=_
    rw [norm_pow_entries w wp,show (fun k=>weights A ρ w 1 j k*y k)=fun k=>weights A ρ w 1 j k*y j by
      funext k;rw [(constant k).2],sum_mul_scalar,weights_rowsum w wp eig,one_mul]
  have e1 : (a-1)*x j-b*y j=0 := by rw [ep.1] at hx;grind
  have e2 : b*x j+(a-1)*y j=0 := by rw [ep.2] at hy;grind
  have t:=sq_mul (a-1) b (x j) (y j)
  rw [e1,e2] at t
  have z : sq (a-1) b*sq (x j) (y j)=0 := by rw [←t];unfold sq;simp only [zero_mul,add_zero]
  have p := sq_pos (Classical.choose_spec nonzero)
  have e : sq (a-1) b=0 := by
    by_cases q:sq (a-1) b=0
    · exact q
    · have nn:=sq_nonneg (a-1) b
      have lt:=OrderedRing.mul_pos (show 0<sq (a-1) b by grind) p
      grind
  obtain ⟨e1,e2⟩:=sq_zero e
  exact ⟨by grind,e2⟩

/-- The nonzero normalized eigenpair is constant if its squared
modulus is at least one; there is no other root on the unit circle. -/
theorem primitive_gap (prim : Primitive A) (rp : 0<ρ)
    (w : Fin d→K) (wp : ∀j,0<w j) (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    {x y : Fin d→K} {a b : K} (ep : EigenPair (normalizedOp A ρ w) x y a b)
    (nonzero : ∃j,x j≠0∨y j≠0) (big : 1≤sq a b) :
    a=1∧b=0∧∃ u v,∀j,x j=u∧y j=v := by
  have ppos (n : Nat) : 0<ρ^n := by
    induction n with
    | zero=>rw [pow_zero];exact OrderedRing.zero_lt_one
    | succ k ih=>rw [pow_succ];exact OrderedRing.mul_pos ih rp
  obtain ⟨n,np,apos⟩:=BridgeGrowth.powers_positive prim
  have powpos:=ppos n
  have strict (i j : Fin d) : 0<weights A ρ w n i j :=
    OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos powpos (posNat (apos n (by omega) i j))) (wp j))
      (Field.IsOrdered.inv_pos_iff.mpr (wp i))
  have epow:=eigen_pair_pow (normalizedOp A ρ w) x y a b ep n
  have pe : 1≤sq (pairPow a b n).1 (pairPow a b n).2 := by
    rw [pairPow_sq]
    have ge (p : Nat) : 1≤(sq a b)^p := by
      induction p with
      | zero=>rw [pow_zero];exact IsPreorder.le_refl _
      | succ p ih=>
        rw [pow_succ]
        have e:=OrderedRing.mul_le_mul_of_nonneg_right ih (sq_nonneg a b)
        rw [one_mul] at e
        exact IsPreorder.le_trans _ _ _ big e
    exact ge n
  obtain ⟨_,_,u,v,constant⟩:=positive_stochastic strict (weights_rowsum w wp eig n) x y nonzero _ _
    (fun i=>by rw [←norm_pow_entries w wp];exact epow.1 i)
    (fun i=>by rw [←norm_pow_entries w wp];exact epow.2 i) pe
  have r:=constant_eigen w wp eig ep nonzero (fun j=>⟨(constant j).1.trans (constant _).1.symm,(constant j).2.trans (constant _).2.symm⟩)
  exact ⟨r.1,r.2,u,v,constant⟩

#print axioms primitive_gap
end SFTDimension.PerronPrimitiveGap

import SFTDimension.PerronMonomialPower
import SFTDimension.PerronConeMax
import SFTDimension.CompatibleSupplierRadius
import SFTDimension.CommonHubMatching
import SFTDimension.RestrictedPowerGap

/-! Internal scalar calculation.
Identify the compiler's deleted-space coefficients with the iterates of
the positive stochastic matrix block obtained from the *same* original
primitive A. All degree powers refer to the unmodified time-one clock.
-/
namespace SFTDimension.PerronStochasticBridge
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse
open IntegralRounding (sum sum_zero sum_pick sum_add magnitude power_nonneg)
open ColumnZeroSumContraction PerronMonomialPower
open PerronHyperplaneDet (quotientMatrix linearMatrix)
open CompatibleSupplierRadius PerronConeMax CommonHubMatching
open Bipartite (mult)
open BridgeSpectral Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : SFTDimension.Mat (d+1) (d+1)}
variable {w : Fin (d+1)→K} {rho : K}

def stoch (A : SFTDimension.Mat (d+1) (d+1)) (rho : K)
    (w : Fin (d+1)→K) (p : Nat) (i j : Fin (d+1)) : K :=
  rho^p*w i*(mult (A.pow p) j i:K)/w j

theorem stoch_mass (rp : 0<rho) (wp : ∀ i,0<w i)
    (we : ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x)
    (p : Nat) : ColMass (stoch A rho w p) 1 := by
  constructor
  · intro i j
    unfold stoch
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (power_nonneg (by grind) p) (by have:=wp i;grind))
        OrderedRing.natCast_nonneg)
      (inv_nonneg_iff.mpr (by have :=wp j;grind))
  · intro j
    have e: (fun i=>stoch A rho w p i j)=
        fun i=>(rho^p/w j)*((mult (A.pow p) j i:K)*w i) := by
      funext i
      unfold stoch
      simp only [Field.div_eq_mul_inv]
      grind
    rw [e,sum_scalar_mul]
    have h := eigen_count w we p j
    rw [Field.div_eq_mul_inv]
    have inv := Field.mul_inv_cancel (show w j≠0 by have:=wp j;grind)
    grind

omit [DecidableLE K] in
theorem stoch_pos (rp : 0<rho) (wp : ∀ i,0<w i)
    {p : Nat} (apos : ∀ i j,0<mult (A.pow p) i j) :
    ∀ i j,0<stoch A rho w p i j := by
  intro i j
  unfold stoch
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedScale.geometric_positive rp p) (wp i))
      (OrderedRing.pos_natCast_of_pos _ (apos j i)))
    (inv_pos_iff.mpr (wp j))

theorem stoch_act (p : Nat) (x : Fin (d+1)→K) (i : Fin (d+1)) :
    act (stoch A rho w p) x i =
    rho^p*w i*row (tr (A.pow p)) (fun j=>x j/w j) i := by
  rw [row_entry,←sum_scalar_mul]
  unfold act stoch
  apply congrArg (sum (d+1))
  funext j
  rw [mult_tr]
  simp only [Field.div_eq_mul_inv]
  grind

/-- Iteration of the literal time-one normalized matrix identifies with
the actual power of the transposed adjacency. No choice of a second
Perron vector is made. -/
theorem stoch_iter (wp : ∀ i,0<w i) (x : Fin (d+1)→K) (p : Nat) :
    iter (stoch A rho w 1) x p=act (stoch A rho w p) x := by
  have inv (i : Fin (d+1)) := Field.mul_inv_cancel (show w i≠0 by have:=wp i;grind)
  let z := fun j=>x j/w j
  have f : ∀ p,iter (stoch A rho w 1) x p=
      fun i=>rho^p*w i*(row (tr A)).pow p z i := by
    intro p
    induction p with
    | zero=>
      funext i
      change x i=rho^0*w i*z i
      rw [pow_zero,one_mul]
      unfold z
      rw [Field.div_eq_mul_inv]
      have h:=inv i
      grind
    | succ p ih=>
      rw [iter,ih]
      funext i
      rw [stoch_act,RestrictedPowerGap.pow_one_eq]
      have t : (fun j=>rho^p*w j*(row (tr A)).pow p z j/w j)=
          fun j=>rho^p*(row (tr A)).pow p z j := by
        funext j
        rw [Field.div_eq_mul_inv]
        have h:=inv j
        grind
      rw [t,(row (tr A)).scale,Lin.pow_succ,pow_succ,pow_succ,pow_zero,one_mul]
      grind
  funext i
  rw [f p,stoch_act,tr_pow,←row_pow]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
/-- Basic iteration identities, with the exponent counted in original
clock steps. -/
theorem iter_add (C : Fin d→Fin d→K) (x : Fin d→K) (m n : Nat) :
    iter C (iter C x m) n=iter C x (m+n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iter,ih,Nat.add_succ,iter]
theorem stoch_blocks (wp : ∀ i,0<w i) (x : Fin (d+1)→K) (p q : Nat) :
    iter (stoch A rho w p) x q=iter (stoch A rho w 1) x (p*q) := by
  induction q with
  | zero=>rfl
  | succ q ih=>
    rw [iter,ih,←stoch_iter wp,iter_add,Nat.mul_succ]

/-- Weighted embedding. Anchor coordinate is fixed by zero column sum;
the other coordinates record the deleted-space entries times w_i. -/
def embedW (w : Fin (d+1)→K) (y : Fin d→K) : Fin (d+1)→K :=
  Fin.cases (-(sum d (fun j=>w j.succ*y j))) (fun j=>w j.succ*y j)

theorem embed_sum_zero (w : Fin (d+1)→K) (y : Fin d→K) :
    vSum (embedW w y)=0 := by
  unfold vSum
  rw [RankFreeEntryDet.sum_first]
  change -(sum d (fun j=>w j.succ*y j))+sum d (fun j=>w j.succ*y j)=0
  grind

theorem zero_sum_eq {x y : Fin (d+1)→K}
    (xs : vSum x=0) (ys : vSum y=0)
    (same : ∀ j : Fin d,x j.succ=y j.succ) : x=y := by
  funext i
  cases i using Fin.cases with
  | zero=>
    unfold vSum at xs ys
    rw [RankFreeEntryDet.sum_first] at xs ys
    rw [show (fun j : Fin d=>x j.succ)=(fun j=>y j.succ) from funext same] at xs
    grind
  | succ j=>exact same j

def scaledC (A : SFTDimension.Mat (d+1) (d+1)) (rho : K)
    (w : Fin (d+1)→K) : Fin d→Fin d→K := fun i j=>rho*quotientMatrix A w i j

/-- Exact, same-clock intertwining of the normalized adjacency with
the compiler's reduced matrix, including the anchor coordinate. -/
theorem intertwine (rp : 0<rho) (wp : ∀ i,0<w i)
    (we : ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x)
    (y : Fin d→K) :
    act (stoch A rho w 1) (embedW w y)=embedW w (act (scaledC A rho w) y) := by
  apply zero_sum_eq
  · rw [sum_act (stoch_mass rp wp we 1),embed_sum_zero,mul_zero]
  · exact embed_sum_zero _ _
  · intro i
    rw [stoch_act,RestrictedPowerGap.pow_one_eq,pow_succ,pow_zero,one_mul,row_entry,
      RankFreeEntryDet.sum_first]
    simp only [mult_tr]
    change rho*w i.succ*((mult A 0 i.succ:K)*(-(sum d (fun j=>w j.succ*y j))/w 0)+
      sum d (fun j=>(mult A j.succ i.succ:K)*(w j.succ*y j/w j.succ))) =
      w i.succ*sum d (fun j=>scaledC A rho w i j*y j)
    have inv (j : Fin (d+1)) := Field.mul_inv_cancel (show w j≠0 by have:=wp j;grind)
    have h : (fun j : Fin d=>(mult A j.succ i.succ:K)*(w j.succ*y j/w j.succ))=
        fun j=>(mult A j.succ i.succ:K)*y j := by
      funext j
      rw [Field.div_eq_mul_inv]
      have :=inv j.succ
      grind
    rw [h]
    have e : (fun j=>scaledC A rho w i j*y j)=fun j=>
        rho*((mult A j.succ i.succ:K)*y j+
          (-(mult A 0 i.succ:K)/w 0)*(w j.succ*y j)) := by
      funext j
      unfold scaledC quotientMatrix
      simp only [Field.div_eq_mul_inv]
      grind
    rw [e,sum_scalar_mul,sum_add,sum_scalar_mul]
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
    grind

theorem intertwined_iter (rp : 0<rho) (wp : ∀ i,0<w i)
    (we : ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x)
    (y : Fin d→K) (p : Nat) :
    iter (stoch A rho w 1) (embedW w y) p=
      embedW w (iter (scaledC A rho w) y p) := by
  induction p with
  | zero=>rfl
  | succ p ih=>rw [iter,ih,intertwine rp wp we,iter]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem scale_iter (C : Fin d→Fin d→K) (a : K) (y : Fin d→K) (p : Nat) :
    iter (fun i j=>a*C i j) y p=fun i=>a^p*iter C y p i := by
  induction p with
  | zero=>funext i;rw [pow_zero,one_mul];rfl
  | succ p ih=>
    rw [iter,ih]
    funext i
    unfold act
    have e : (fun j=>a*C i j*(a^p*iter C y p j))=
        fun j=>a^(p+1)*(C i j*iter C y p j) := by
      funext j;rw [pow_succ];grind
    rw [e,sum_scalar_mul]
    rfl

theorem embed_basis_l1 (wp : ∀ i,0<w i) (j : Fin d) :
    l1 (embedW w (basisVec j))=2*w j.succ := by
  unfold l1
  rw [RankFreeEntryDet.sum_first]
  have e : (fun i=>w i.succ*basisVec (K:=K) j i)=
      fun i=>if i=j then w j.succ else 0 := by
    funext i
    unfold basisVec
    by_cases h:i=j <;> simp [h,mul_one,mul_zero]
  change magnitude (-(sum d (fun i=>w i.succ*basisVec (K:=K) j i)))+
      sum d (fun i=>magnitude (w i.succ*basisVec (K:=K) j i))=_
  rw [e,sum_pick,mag_neg,show magnitude (w j.succ)=w j.succ from if_pos (by have :=wp j.succ;grind)]
  have e' : (fun i=>magnitude (w i.succ*basisVec (K:=K) j i))=
      fun i=>if i=j then w j.succ else 0 := by
    funext i
    rw [congrFun e i]; by_cases q:i=j <;> simp [q,magnitude] <;> have := wp j.succ <;> grind
  rw [e',sum_pick]
  grind

/-- One positive block followed by q repetitions, no assumptions on
the period set or on the rank of the deleted hyperplane. -/
theorem weighted_entry_bound (rp : 0<rho) (wp : ∀ i,0<w i)
    (we : ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x)
    (p q : Nat) {theta : K} (th : theta≤1)
    (anchor : ∀ j,theta≤stoch A rho w p 0 j) (i j : Fin d) :
    w i.succ*(magnitude (entryPower (quotientMatrix A w) (p*q) i j)*rho^(p*q))
      ≤ (1-theta)^q*(2*w j.succ) := by
  let y := basisVec (K:=K) j
  let x := embedW w y
  have h := contraction_iter (stoch_mass rp wp we p) 0 anchor th x
    (embed_sum_zero _ _) q
  rw [stoch_blocks wp,intertwined_iter rp wp we] at h
  have p' := h.2
  rw [show l1 x=2*w j.succ from embed_basis_l1 wp j] at p'
  have e := term_le_sum (fun k=>magnitude (embedW w (iter (scaledC A rho w) y (p*q)) k))
    (fun k=>mag_nonneg _) i.succ
  change magnitude (w i.succ*iter (scaledC A rho w) y (p*q) i)≤_ at e
  have z : iter (scaledC A rho w) y (p*q)=
      fun k=>rho^(p*q)*entryPower (quotientMatrix A w) (p*q) k j :=
    scale_iter _ rho y (p*q)
  rw [z,mag_mul,mag_mul,show magnitude (w i.succ)=w i.succ from if_pos (by have:=wp i.succ;grind),
    show magnitude (rho^(p*q))=rho^(p*q) from if_pos (power_nonneg (by grind) _)] at e
  change w i.succ*(rho^(p*q)*magnitude (entryPower (quotientMatrix A w) (p*q) i j))≤_ at e
  have eq : rho^(p*q)*magnitude (entryPower (quotientMatrix A w) (p*q) i j)=
      magnitude (entryPower (quotientMatrix A w) (p*q) i j)*rho^(p*q) := by grind
  rw [eq] at e
  rw [z] at p'
  exact IsPreorder.le_trans _ _ _ e p'

#print axioms stoch_iter
#print axioms intertwine
#print axioms weighted_entry_bound
end SFTDimension.PerronStochasticBridge

import SFTDimension.PerronStochasticBridge
import SFTDimension.PerronSmallPowerInverse
import SFTDimension.StableInverseSign
import SFTDimension.AnalyticSparePolynomial
import SFTDimension.PreparedUnconditionalAlgebra

/-! A strictly exterior small-power certificate from the original positive eigenfunctional. -/
namespace SFTDimension.PerronSmallPowerSimpleClosure
open Lean.Grind Semiring Std Bipartite AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero magnitude)
open PerronStochasticBridge PerronMonomialPower PerronHyperplaneDet
open PerronConeMax CompatibleSupplierRadius PerronSmallPowerInverse StableInverseSign
open AnalyticSpareBounds
open StableFactorInverse Field.IsOrdered
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat} {A : SFTDimension.Mat (d+1) (d+1)}
variable {w : Fin (d+1)→K} {rho : K}

/-- The global constant is positive even at deleted rank zero.
Use min/max of the original positive vector, not of its empty tail. -/
theorem one_small_power (arch : Arch K) (prim : Primitive A)
    (rp : 0<rho) (wp : ∀ i,0<w i)
    (we : ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x) :
    ∃ (m : Nat) (t : K),0<m ∧ rho<t ∧
      NormBound t ((1:K)/2) (mpow (linearMatrix (quotientMatrix A w)) m) := by
  obtain ⟨p,pp,apos⟩:=BridgeGrowth.powers_positive prim
  let S := stoch A rho w p
  have pos := stoch_pos rp wp (apos p (by omega))
  obtain ⟨a,amin⟩ := finite_min (fun j=>S 0 j) 0
  let theta : K := S 0 a/2
  have ap := pos 0 a
  have twop : (0:K)<2 := by grind [OrderedRing.zero_lt_one (R:=K)]
  have tp : 0<theta := by
    unfold theta
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos ap (inv_pos_iff.mpr twop)
  have th2 : theta+theta=S 0 a := by
    unfold theta
    rw [Field.div_eq_mul_inv]
    have h:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
    grind
  have Sa : S 0 a≤1 := by
    have mass := stoch_mass rp wp we p
    have e := term_le_sum (fun i=>S i a) (fun i=>mass.nonneg i a) 0
    rw [mass.col] at e
    exact e
  have t1 : theta<1 := by grind
  have anch (j : Fin (d+1)) : theta≤S 0 j := by
    have :=amin j
    grind
  obtain ⟨lo,hlo⟩:=finite_min w 0
  obtain ⟨hi,hhi⟩:=finite_max w 0
  let L : K := ((d+1:Nat):K)*2*w hi/w lo
  have lp : 0<L := by
    unfold L
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos
      (OrderedRing.mul_pos
        (OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos _ (by omega)) twop) (wp hi))
      (inv_pos_iff.mpr (wp lo))
  let tol : K := (1:K)/(4*L)
  have tlp : 0<tol := by
    unfold tol
    rw [Field.div_eq_mul_inv,one_mul]
    exact inv_pos_iff.mpr (OrderedRing.mul_pos (by grind) lp)
  obtain ⟨q,qp,qsmall⟩:=OrderedScale.geometric_small arch
    (by grind : 0<1-theta) (by grind : 1-theta<1) tlp 1
  let m := p*q
  have mp : 0<m := Nat.mul_pos pp (by omega)
  let c := (1-theta)^q
  have cn : 0≤c := IntegralRounding.power_nonneg (by grind) q
  let R : Fin d→Fin d→K := fun i j=>magnitude (entryPower (quotientMatrix A w) m i j)*rho^m
  have Rn (i j : Fin d) : 0≤R i j :=
    OrderedRing.mul_nonneg (mag_nonneg _) (IntegralRounding.power_nonneg (by grind) m)
  have small_entry (i j : Fin d) : R i j≤c*2*w hi/w lo := by
    have e := weighted_entry_bound rp wp we p q (by grind) anch i j
    have l := OrderedRing.mul_le_mul_of_nonneg_right (hlo i.succ) (Rn i j)
    have h := OrderedRing.mul_le_mul_of_nonneg_left (hhi j.succ)
      (OrderedRing.mul_nonneg cn (by grind : (0:K)≤2))
    have Rb : w lo*R i j≤c*2*w hi := by
      change w i.succ*R i j≤c*(2*w j.succ) at e
      grind
    have inv := inv_pos_iff.mpr (wp lo)
    have r := OrderedRing.mul_le_mul_of_nonneg_right Rb (show 0≤(w lo)⁻¹ by grind)
    have one := Field.mul_inv_cancel (show w lo≠0 by have :=wp lo;grind)
    rw [Field.div_eq_mul_inv]
    rwa [CommSemiring.mul_comm (w lo) (R i j),mul_assoc (R i j),one,mul_one] at r
  have row (i : Fin d) : sum d (R i)≤(1:K)/4 := by
    have e:=sum_mono (f:=R i) (g:=fun _ : Fin d=>c*2*w hi/w lo)
      (small_entry i)
    rw [sum_const] at e
    have pos : 0≤c*2*w hi/w lo := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg cn (by grind)) (by have:=wp hi;grind))
        (inv_nonneg_iff.mpr (by have:=wp lo;grind))
    have t:=OrderedRing.mul_le_mul_of_nonneg_right
      (show (d:K)≤((d+1:Nat):K) by grind) pos
    have r := OrderedRing.mul_le_mul_of_nonneg_right qsmall (show 0≤L by grind)
    have eq:tol*L=(1:K)/4 := by
      unfold tol
      simp only [Field.div_eq_mul_inv,one_mul]
      have h := Field.mul_inv_cancel (show (4:K)*L≠0 by grind)
      have h' := Field.mul_inv_cancel (show (4:K)≠0 by grind)
      grind
    have eq' : ((d+1:Nat):K)*(c*2*w hi/w lo)=c*L := by
      unfold L
      simp only [Field.div_eq_mul_inv]
      grind
    rw [eq'] at t
    rw [eq] at r
    exact IsPreorder.le_trans _ _ _ e (IsPreorder.le_trans _ _ _ t r)
  obtain ⟨t,rt,nt⟩:=exterior_norm arch rp (quotientMatrix A w) m row
  exact ⟨m,t,mp,rt,nt⟩


section PolynomialOnly
variable {k : Nat} {E : M K k} {r : K}

/-- The actual scalar certificate directly from a small power. No
finite determinant approximation or new matrix-sign argument required. -/
theorem from_small_power_simple (arch : Arch K) (rp : 0≤r)
    (ep : Polynomial E) (late : AnalyticMatrix.Delayed 1 E)
    {m : Nat} (mp : 0<m) (small : NormBound r ((1:K)/2) (mpow E m)) :
    ∃ P : List K, PerronDivision.coeff P=det (sub I E) ∧
      PerronDivision.coeff P 0=1 ∧ StableInv r (PerronDivision.coeff P) ∧
      ∀ s,0≤s→s≤r→0<PerronDivision.eval s P := by
  obtain ⟨b,bp,bound⟩:=PerronRootLift.polynomial_bound E r rp ep
  have two : 0<(2:K):=by grind [OrderedRing.zero_lt_one (R:=K)]
  have c0 : (0:K)≤(1:K)/2 := by
    rw [Field.div_eq_mul_inv,one_mul]
    exact inv_nonneg_iff.mpr (by grind)
  have c2 : (1:K)/2+1/2≤1 := by
    simp only [Field.div_eq_mul_inv,one_mul]
    have e:=Field.mul_inv_cancel (show (2:K)≠0 by grind)
    grind
  have st := stable_det_of_small_power rp bp late bound mp c0 c2 small
  obtain ⟨L,hL⟩:=ep
  obtain ⟨J,hJ⟩:= (AnalyticSpareBounds.I_poly (K:=K) (d:=k) : Polynomial (I:M K k))
  let D:=L+J+1
  have poly (i j : Fin k) (n : Nat) (hn:D≤n) : sub I E i j n=0 := by
    rw [sub,add,neg,hJ i j n (by unfold D at hn;omega),hL i j n (by unfold D at hn;omega),AddCommGroup.neg_zero,add_zero]
  let N := (k+1)*D
  have fin : ∀ i,N≤i→det (sub I E) i=0 := SeriesAdjugate.det_finite (sub I E) D (by unfold D;omega) poly
  let P := polyList (det (sub I E)) N
  have pe : PerronDivision.coeff P=det (sub I E) := coeff_polyList_exact _ N fin
  have hc : PerronDivision.coeff P 0=1 := by
    rw [pe,SeriesBlockComparison.det_at_zero (SeriesBlockComparison.deep_sub_identity late)]
  have iv : StableInv r (PerronDivision.coeff P):=by rw [pe];exact st
  exact ⟨P,pe,hc,iv,positive_of_inverse arch rp P hc iv⟩

end PolynomialOnly

/-- All data for the additional certified factor constructor,
formulated independently of editing the original inductive type. -/
theorem primitive_certificate (arch : Arch K) (prim : Primitive A)
    (rp : 0<rho) (wp : ∀ i,0<w i)
    (we : ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x) :
    ∃ (t : K) (P : List K),rho<t ∧ PerronDivision.coeff P 0=1 ∧
      StableInv t (PerronDivision.coeff P) ∧
      (∀ s,0<s→s≤t→0<PerronDivision.eval s P) ∧
      det (MarkedBorder.logicalPresentation (K:=K) (ShortCycleTable.unit A))=
        normalized rho (PerronDivision.coeff P) := by
  let E := linearMatrix (quotientMatrix A w)
  have ep : Polynomial E := ⟨2,fun i j n hn=>if_neg (by omega)⟩
  have el : AnalyticMatrix.Delayed 1 E := fun i j n hn=>if_neg (by omega)
  obtain ⟨m,t,mp,rt,small⟩:=one_small_power arch prim rp wp we
  obtain ⟨P,eq,constant,inv,positive⟩:=from_small_power_simple arch (by grind) ep el mp small
  refine ⟨t,P,rt,constant,inv,fun s sp st=>positive s (by grind) st,?_⟩
  rw [eq,hyperplane_det rp w wp we]

#print axioms one_small_power
#print axioms primitive_certificate
end SFTDimension.PerronSmallPowerSimpleClosure

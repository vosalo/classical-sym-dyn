import SFTDimension.PerronHyperplaneDet
import SFTDimension.ColumnZeroSumContraction
import SFTDimension.OrderedScaleFeasibility

/-! Connect actual series powers to
constant matrix powers and their weighted finite mass. -/
namespace SFTDimension.PerronMonomialPower
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)
open ColumnZeroSumContraction (act iter)
open PerronHyperplaneDet (linearMatrix)
open Field.IsOrdered
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d : Nat}

def mono (h : Nat) (a : K) (n : Nat) : K := if n=h then a else 0
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem mono_mul (h k : Nat) (a b : K) :
    mul (mono h a) (mono k b)=mono (h+k) (a*b) := by
  funext n
  by_cases q:n=h+k
  · subst n
    let j : Fin (h+k+1) := ⟨k,by omega⟩
    rw [mul,total,mono,if_pos rfl,←sum_pick j (a*b)]
    apply congrArg (sum (h+k+1))
    funext l
    by_cases t:l=j
    · subst l
      rw [if_pos rfl,mono,mono,if_pos (show j.val=k from rfl),if_pos (by dsimp [j];omega)]
    · rw [if_neg t,mono,mono,if_neg (show l.val≠k from fun x=>t (Fin.ext x)),mul_zero]
  · rw [mono,if_neg q,mul,total]
    apply sum_zero
    intro l
    by_cases t:l.val=k
    · have : n-l.val≠h := by have :=l.isLt;omega
      rw [mono,if_neg this,zero_mul]
    · rw [mono,mono,if_neg t,mul_zero]

def basisVec (j : Fin d) : Fin d→K := fun i=>if i=j then 1 else 0
def entryPower (C : Fin d→Fin d→K) (m : Nat) (i j : Fin d) : K :=
  iter C (basisVec j) m i

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] in
theorem series_power (C : Fin d→Fin d→K) (m : Nat) :
    mpow (linearMatrix C) m=fun i j=>mono m (entryPower C m i j) := by
  induction m with
  | zero=>
    funext i j n
    unfold mpow I identity entryPower iter basisVec mono
    by_cases t:i=j <;> by_cases q:n=0 <;> simp [t,q,unit]
  | succ m ih=>
    rw [mpow,ih]
    funext i j n
    unfold compose
    change sum d (fun k=>mul (mono 1 (C i k)) (mono m (entryPower C m k j)) n)=_
    simp only [mono_mul,Nat.add_comm 1 m]
    by_cases q:n=m+1
    · rw [show (fun k=>mono (m+1) (C i k*entryPower C m k j) n)=
        (fun k=>C i k*entryPower C m k j) from funext (fun k=>if_pos q)]
      rw [mono,if_pos q]
      rfl
    · rw [mono,if_neg q]
      exact sum_zero _ (fun k=>if_neg q)

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem mono_mass (r : K) (h n : Nat) (a : K) :
    mass r (mono h a) n=if h<n then magnitude a*r^h else 0 := by
  by_cases hn:h<n
  · let j : Fin n := ⟨h,hn⟩
    rw [if_pos hn,mass,total,←sum_pick j (magnitude a*r^h)]
    apply congrArg (sum n)
    funext l
    by_cases q:l=j
    · subst l
      rw [if_pos rfl,weight,mono,if_pos (show j.val=h from rfl)]
    · rw [if_neg q,weight,mono,if_neg (show l.val≠h from fun t=>q (Fin.ext t)),
        show magnitude (0:K)=0 from if_pos (IsPreorder.le_refl _),zero_mul]
  · rw [if_neg hn,mass,total]
    apply sum_zero
    intro l
    rw [weight,mono,if_neg (by have:=l.isLt;omega),
      show magnitude (0:K)=0 from if_pos (IsPreorder.le_refl _),zero_mul]

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
/-- Row mass is controlled by one finite weighted absolute row sum;
this holds at every truncation, including truncations before degree m. -/
theorem row_to_norm {r b : K} (_rp : 0≤r) (bp : 0≤b)
    (C : Fin d→Fin d→K) (m : Nat)
    (row : ∀ i,sum d (fun j=>magnitude (entryPower C m i j)*r^m)≤b) :
    NormBound r b (mpow (linearMatrix C) m) := by
  intro n i
  rw [series_power]
  simp only [mono_mass]
  by_cases hn:m<n
  · simpa only [if_pos hn] using row i
  · simp only [if_neg hn]
    rwa [sum_zero _ (fun _=>rfl)]

omit [DecidableLE K] in
/-- Exterior radius without an explicit power of 2 in a denominator.
Use Arch.small once and the checked rad_linear estimate. -/
theorem exterior (arch : Arch K) {rho : K} (rp : 0<rho) (m : Nat) :
    ∃ t : K,rho<t ∧ t^m≤2*rho^m := by
  let c : K := (2:K)^m+1
  have two : (0:K)≤2 := by grind [OrderedRing.zero_le_one (R:=K)]
  have pn := power_nonneg two m
  have cn : 0≤c := by unfold c;grind
  obtain ⟨δ,dp,hδ⟩:=arch.small 1 OrderedRing.zero_lt_one c cn
  have d1 := OrderedRing.mul_le_mul_of_nonneg_right
    (show (1:K)≤c by unfold c;grind) (show 0≤δ by grind)
  have dn : δ≤1 := by rw [one_mul] at d1;grind
  have bound := OrderedScale.rad_linear (show 0≤δ by grind) dn m
  have b2 := OrderedRing.mul_le_mul_of_nonneg_right
    (show (2:K)^m-1≤c by unfold c;grind) (show 0≤δ by grind)
  have powb : (1+δ)^m≤2 := by unfold rad at bound;grind
  refine ⟨rho*(1+δ),?_,?_⟩
  · have t:=OrderedRing.mul_lt_mul_of_pos_left (show (1:K)<1+δ by grind) rp
    rwa [mul_one] at t
  · rw [CommSemiring.mul_pow]
    have t:=OrderedRing.mul_le_mul_of_nonneg_left powb (power_nonneg (by grind : 0≤rho) m)
    grind

theorem exterior_norm (arch : Arch K) {rho : K} (rp : 0<rho)
    (C : Fin d→Fin d→K) (m : Nat)
    (row : ∀ i,sum d (fun j=>magnitude (entryPower C m i j)*rho^m)≤(1:K)/4) :
    ∃ t : K, rho<t ∧ NormBound t ((1:K)/2) (mpow (linearMatrix C) m) := by
  obtain ⟨t,rt,tm⟩:=exterior arch rp m
  have one2 : (0:K)≤(1:K)/2 := by
    rw [Field.div_eq_mul_inv,one_mul]
    exact inv_nonneg_iff.mpr (by grind [OrderedRing.zero_le_one (R:=K)])
  refine ⟨t,rt,row_to_norm (by grind) one2 C m (fun i=>?_ )⟩
  have h := sum_mono (f:=fun j=>magnitude (entryPower C m i j)*t^m)
    (g:=fun j=>magnitude (entryPower C m i j)*(2*rho^m))
    (fun j=>OrderedRing.mul_le_mul_of_nonneg_left tm (mag_nonneg _))
  have e : (fun j=>magnitude (entryPower C m i j)*(2*rho^m))=
      fun j=>(magnitude (entryPower C m i j)*rho^m)*2 := by funext j;grind
  rw [e] at h
  have t2 := OrderedRing.mul_le_mul_of_nonneg_right (row i)
    (show (0:K)≤2 by grind [OrderedRing.zero_le_one (R:=K)])
  have eq : ((1:K)/4)*2=1/2 := by
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv,one_mul,one_mul]
    have h := Field.mul_inv_cancel (show (4:K)≠0 by grind [OrderedRing.zero_lt_one (R:=K)])
    have g := Field.mul_inv_cancel (show (2:K)≠0 by grind [OrderedRing.zero_lt_one (R:=K)])
    grind
  rw [eq] at t2
  apply IsPreorder.le_trans _ _ _ h
  rw [sum_mul_scalar]
  exact t2

#print axioms series_power
#print axioms exterior_norm
end SFTDimension.PerronMonomialPower

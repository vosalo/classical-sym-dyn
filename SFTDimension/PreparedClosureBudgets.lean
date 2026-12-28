import SFTDimension.UniformAcceptedClosure
import SFTDimension.PreparedCompatibleSpectral

/-! Choose the remaining fixed numerical budgets before obtaining
actual cap depth, rank, phase permutation, or comparison. -/
namespace SFTDimension.PreparedClosureBudgets
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open PrepaidPorts.Board CommonHubMatching CompatibleSupplierRadius
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- Common uniform old and paid bounds are fixed before actual errors.
Shrinking the radius increases a only by R0-r, so the paid budget is
literally equal to the original one with the original error. -/
theorem budgets {R0 M S x : K} (Rp : 0≤R0) (R1 : R0<1)
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) :
    ∃ B B0 β γ : K,1≤B ∧ 1≤B0 ∧ R0<β ∧ β<1 ∧ 0≤β ∧ 0≤γ ∧ 1+β*γ≤γ ∧
    ∀ η : K,0<η→∃ a b e y : K,0<a ∧ 0<b ∧ 0<e ∧ 0<y ∧
      oldNormBudget R0 M x a b e≤B ∧ oldWeightBudget R0 M S a b e y≤B ∧
      R0+(a+b)≤β ∧ (a+b)*S≤η ∧
      ∀ r : K,0≤r→r≤R0→paidNormBudget 10 r M S x (a+(R0-r)) b e y≤B0 := by
  let BN := oldNormBudget R0 M x 1 1 1
  let BW := oldWeightBudget R0 M S 1 1 1 1
  let B := BN+BW
  let B0 := paidNormBudget 10 R0 M S x 1 1 1 1
  let β := (R0+1)/2
  let γ := (1-β)⁻¹
  have βr : R0<β := by unfold β;grind
  have β1 : β<1 := by unfold β;grind
  have γp : 0<γ := Field.IsOrdered.inv_pos_iff.mpr (by grind)
  have γeq : (1-β)*γ=1 := Field.mul_inv_cancel (by grind)
  have b1 : 1≤BN := by unfold BN oldNormBudget;grind
  have b2 : 1≤BW := by
    have p:=OrderedRing.mul_nonneg (show 0≤((1:K)+1)+M by grind) Sp
    unfold BW oldWeightBudget
    grind
  have B1 : 1≤B := by unfold B;grind
  have B01 : 1≤B0 := by
    have S0 : 0≤paidInventory 10 S := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
    have A:=OrderedRing.mul_le_mul_of_nonneg_right (show (1:K)≤1+paidInventory 10 S by grind) (show (0:K)≤1+BN+BW by grind)
    have B':=OrderedRing.mul_le_mul_of_nonneg_right A (show (0:K)≤1+1 by grind)
    unfold B0 paidNormBudget
    change 1≤(1+paidInventory 10 S)*(1+BN+BW)*(1+1)
    grind
  refine ⟨B,B0,β,γ,B1,B01,βr,β1,by grind,by grind,by grind,?_⟩
  intro η ηp
  let z := if η≤β-R0 then η else β-R0
  have zp : 0<z := by unfold z;split <;> grind
  have zη : z≤η := by unfold z;split <;> grind
  have zβ : z≤β-R0 := by unfold z;split <;> grind
  let a := z/(2*(1+S))
  have denp : 0<(2:K)*(1+S) := OrderedRing.mul_pos (by grind) (by grind)
  have ap : 0<a := div_pos zp denp
  have aeq : a*(2*(1+S))=z := Field.div_mul_cancel (by grind)
  have as0 := OrderedRing.mul_nonneg (show 0≤a by grind) Sp
  have a1 : a≤1 := by grind
  have ab : R0+(a+a)≤β := by grind
  have small : (a+a)*S≤η := by grind
  have nb : oldNormBudget R0 M x a a 1≤BN := by unfold BN oldNormBudget;grind
  have wb : oldWeightBudget R0 M S a a 1 1≤BW := by unfold BW oldWeightBudget;grind
  refine ⟨a,a,1,1,ap,ap,by grind,by grind,by unfold B;grind,by unfold B;grind,ab,small,?_⟩
  intro r rp le
  have eqN : oldNormBudget r M x (a+(R0-r)) a 1=oldNormBudget R0 M x a a 1 := by unfold oldNormBudget;grind
  have eqW : oldWeightBudget r M S (a+(R0-r)) a 1 1=oldWeightBudget R0 M S a a 1 1 := by unfold oldWeightBudget;grind
  unfold paidNormBudget
  rw [eqN,eqW]
  exact paidNormBudget_uniform 10 R0 M S x a a 1 1 Sp a1 a1 (IsPreorder.le_refl _) (IsPreorder.le_refl _)

/-- Fixed outer-radius inventories from the first-return mass. -/
theorem inventories {s M : K} (sp : 0<s) (mp : 0≤M) (E : Nat) :
    ∃ S0 x : K, 0≤S0 ∧ 0≤x ∧ M≤s^(2*(E+1))*S0 ∧ M≤s^(E+1)*x := by
  refine ⟨M/s^(2*(E+1)),M/s^(E+1),?_,?_,?_,?_⟩
  · rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg mp (Field.IsOrdered.inv_nonneg_iff.mpr (power_nonneg (by grind) _))
  · rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg mp (Field.IsOrdered.inv_nonneg_iff.mpr (power_nonneg (by grind) _))
  · rw [CommSemiring.mul_comm,Field.div_mul_cancel (by have q:=OrderedScale.geometric_positive sp (2*(E+1));grind)];exact IsPreorder.le_refl _
  · rw [CommSemiring.mul_comm,Field.div_mul_cancel (by have q:=OrderedScale.geometric_positive sp (E+1);grind)];exact IsPreorder.le_refl _

theorem finite_upper (f : Nat→Nat) (n : Nat) : ∃ k,∀ i≤n,f i<k := by
  induction n with
  | zero=>
    refine ⟨f 0+1,?_⟩
    intro i hi
    have heq : i=0 := by omega
    rw [heq]
    omega
  | succ n ih=>
    obtain ⟨k,hk⟩:=ih
    refine ⟨max k (f (n+1)+1),fun i hi=>?_⟩
    by_cases q:i≤n
    · have h:=hk i q;omega
    · have h : i=n+1 := by omega
      rw [h];omega

#print axioms budgets
#print axioms inventories
end SFTDimension.PreparedClosureBudgets

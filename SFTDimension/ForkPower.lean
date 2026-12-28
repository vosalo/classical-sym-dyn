import SFTDimension.ForkDecision

/-! Synchronizing forward products and reverse lags at a common power. -/
namespace SFTDimension.Shear
open Bipartite Components MultiBridgeImage
variable {d e p : Nat} {A : Mat d d} {B : Mat e e} {R : Mat d e}

theorem power_product (pos : 0 < p) (h : Product A B R) :
    Product (A.pow p) (B.pow p) R := by
  induction h with
  | nil _ => exact .nil _
  | edge h => exact .edge (PowerLift.power_edge h pos)
  | append _ _ u v => exact u.append v

theorem pad_reverse (pos : 0 < p) (h : Product A B R) :
    ∃ S m, SE A B R S m ∧ p ∣ m := by
  obtain ⟨S,m,q⟩ := PairedProduct.enrich h
  refine ⟨_,_,(q.padL (m*p-m)).se,?_⟩
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ pos)]
  exact Nat.dvd_mul_left _ _

theorem power_recurrent (_pos : 0 < p) (h : ∀ i, Reach A i i) :
    ∀ i, Reach (A.pow p) i i := by
  intro i
  obtain ⟨n,k,t⟩ := (h i).pow
  apply positive_power_reach k
  rw [CycleFire.pow_mul]
  exact (show Cyclic.Reach A i i n from t).repeat p

#print axioms power_product
#print axioms pad_reverse
#print axioms power_recurrent
end SFTDimension.Shear

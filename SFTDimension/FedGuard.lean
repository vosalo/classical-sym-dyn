import SFTDimension.FedAlign
import SFTDimension.FedPad

/-! Effective tests for a finite-order sink and full access at some return. -/
namespace SFTDimension.CycleFire
open Bridge BridgeTransport Bipartite MultiBridgeImage ArithMixReduce LocalCost
variable {d e n : Nat} {P : Mat d d} {X : Mat d e} {H : Mat e e}

theorem order_fact (hn : 0 < n) (cy : H.pow n = Mat.id e) :
    H.pow (fact e) = Mat.id e := by
  have pos (i : Fin e) : 0 < mult (H.pow (fact e)) i i :=
    returns (dvd_fact (Nat.le_refl e)) (positive_power_reach hn
      (by rw [cy]; simp [mult,Mat.id,unitVec]))
  have grow (i j : Fin e) (k : Nat) :
      mult (H.pow (fact e)) i j ≤ mult (H.pow ((k+1)*fact e)) i j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,show H.pow ((k+1)*fact e + fact e) =
        (H.pow ((k+1)*fact e)).thenM (H.pow (fact e)) from Mat.ext (funext (H.pow_add _ _))]
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_right _ (pos j)) (term_le _ _ _ _ _))
  apply AllSFT.by_mult
  intro i j
  have u := grow i j (n-1)
  rw [Nat.sub_add_cancel hn,Nat.mul_comm,repeats cy] at u
  apply Nat.le_antisymm u
  by_cases h : i = j
  · subst j
    rw [show mult (Mat.id e) i i = 1 by simp [mult,Mat.id,unitVec]]
    exact pos i
  · simp [mult,Mat.id,unitVec,h]

def cyclicTest (H : Mat e e) : Bool :=
  decide (∀ i j, mult (H.pow (fact e)) i j = mult (Mat.id e) i j)

theorem cyclicTest_iff : cyclicTest H = true ↔ ∃ n, 0 < n ∧ H.pow n = Mat.id e := by
  rw [cyclicTest,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨_,fact_pos e,AllSFT.by_mult h⟩
  · rintro ⟨k,hk,h⟩
    rw [order_fact hk h]
    intros; rfl

private theorem hit_column {i : Fin d} {j : Fin e} {k : Nat}
    (h : 0 < mult (bridgePower P X H k) i j) :
    ∃ t a, 0 < mult (X.thenM (H.pow a)) t j := by
  induction k generalizing i with
  | zero => simp [bridgePower,mult,zero] at h
  | succ k ih =>
    rw [Nat.add_comm,connector_add,show bridgePower P X H 1 = X by simp [bridgePower,Mat.pow]] at h
    change 0 < atPos _ (i,j) at h
    rw [read] at h
    by_cases b : 0 < mult (X.thenM (H.pow k)) i j
    · exact ⟨i,k,b⟩
    have z : 0 < mult ((P.pow 1).thenM (bridgePower P X H k)) i j := by
      simp only [atPos] at h
      omega
    obtain ⟨t,_,p⟩ := split_pos z
    exact ih p

def fedTest (_P : Mat d d) (X : Mat d e) (H : Mat e e) : Bool :=
  decide (∀ j, ∃ i, ∃ a : Fin (fact e), 0 < mult (X.thenM (H.pow a.val)) i j)

theorem fedTest_iff (p : Primitive P) (hn : 0 < n) (cy : H.pow n = Mat.id e) :
    fedTest P X H = true ↔ Fed P X H := by
  rw [fedTest,decide_eq_true_eq]
  constructor
  · intro h
    apply primitive_fed p hn cy
    intro j
    obtain ⟨i,a,s⟩ := h j
    exact ⟨i,a.val,s⟩
  · rintro ⟨k,_,b⟩ j
    obtain ⟨i,a,s⟩ := hit_column (b ⟨0,p.1⟩ j)
    have cut : H.pow a = H.pow (a % fact e) := by
      apply Mat.ext
      funext x
      conv => lhs; rw [← Nat.mod_add_div a (fact e), Nat.mul_comm (fact e), Mat.pow_add,
        repeats (order_fact hn cy)]
      rfl
    rw [cut] at s
    exact ⟨i,⟨a % fact e,Nat.mod_lt _ (fact_pos e)⟩,s⟩

#print axioms order_fact
#print axioms cyclicTest_iff
#print axioms fedTest_iff
end SFTDimension.CycleFire

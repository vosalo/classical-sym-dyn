import SFTDimension.HubPowers

/-!
## Checking large return counts using small moduli

We prove the lcm bound by finite differences. The array in the proof
is not part of the decision algorithm.
-/
namespace SFTDimension.Hub.Residues

private def cell (M : Nat) : Nat → Nat → Nat
  | 0, i => M/(i+1)
  | k+1, i => cell M k i - cell M k (i+1)

variable {M K : Nat}

private theorem ratio (h : ∀ j, 1 ≤ j → j ≤ K → j ∣ M) (k i : Nat)
    (hi : i+k+2 ≤ K) :
    cell M k i * (i+1) = cell M k (i+1) * (i+k+2) := by
  induction k generalizing i with
  | zero =>
    simp only [cell,Nat.add_zero]
    rw [Nat.div_mul_cancel (h (i+1) (by omega) (by omega)),
        Nat.div_mul_cancel (h (i+2) (by omega) (by omega))]
  | succ k ih =>
    rw [cell,cell,Nat.sub_mul,Nat.sub_mul,ih i (by omega)]
    rw [show i+(k+1)+2 = (i+1)+k+2 by omega,← ih (i+1) (by omega)]
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_two]
    omega

private theorem positive (hm : 0 < M) (h : ∀ j, 1 ≤ j → j ≤ K → j ∣ M)
    (k i : Nat) (hi : i+k+1 ≤ K) : 0 < cell M k i := by
  induction k generalizing i with
  | zero =>
    rw [cell]
    exact Nat.div_pos (Nat.le_of_dvd hm (h _ (by omega) (by omega))) (by omega)
  | succ k ih =>
    rw [cell]
    apply Nat.sub_pos_of_lt
    apply Nat.lt_of_mul_lt_mul_right
    rw [ratio h k i (by omega)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (ih _ (by omega))

private theorem lower (hm : 0 < M) (h : ∀ j, 1 ≤ j → j ≤ K → j ∣ M)
    (r k i : Nat) (hi : i+k+r+1 ≤ K) : 2^r ≤ cell M k i := by
  induction r generalizing k i with
  | zero => exact positive hm h k i (by omega)
  | succ r ih =>
    have u := ih (k+1) i (by omega)
    have v := ih k (i+1) (by omega)
    rw [cell] at u
    have := Nat.two_pow_pos r
    rw [Nat.pow_succ]
    omega

theorem lcm_lower (hm : 0 < M) (k : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ k+1 → j ∣ M) : 2^k ≤ M := by
  simpa [cell] using lower hm h k 0 0 (by omega)

theorem exact_of_le {x y k : Nat} (hx : x < 2^k) (xy : y ≤ x)
    (h : ∀ j, 1 ≤ j → j ≤ k+1 → x%j = y%j) : x = y := by
  apply Classical.byContradiction
  intro ne
  have b := lcm_lower (M:=x-y) (by omega) k (by
    intro j hj hk
    have e := h j hj hk
    have a := Nat.mod_add_div x j
    have b := Nat.mod_add_div y j
    refine ⟨x/j-y/j,?_⟩
    rw [Nat.mul_sub]
    omega)
  omega

theorem exact_of_small {x y k : Nat} (hx : x < 2^k) (hy : y < 2^k)
    (h : ∀ j, 1 ≤ j → j ≤ k+1 → x%j = y%j) : x = y := by
  rcases Nat.le_total y x with le | le
  · exact exact_of_le hx le h
  · exact (exact_of_le hy le fun j hj hk => (h j hj hk).symm).symm

end SFTDimension.Hub.Residues
namespace SFTDimension.Hub
open Bipartite
variable {d e b : Nat} {A : Mat d d} {B : Mat e e} {H : Hub A} {K : Hub B}

def Binary (A : Mat d d) := ∀ i j, mult A i j ≤ 1

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (bound : ∀ i, f i ≤ C) : (xs.map f).sum ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bound i)

theorem product_bound (H : Hub A) (ha : Binary A) (hd : d ≤ 2^b)
    (n : Nat) (i j : Fin d) : mult (H.product n) i j ≤ 2^(b*n) := by
  induction n generalizing j with
  | zero => simpa [product] using ha i j
  | succ n ih =>
    rw [product,mul_sum]
    refine Nat.le_trans (sum_bound _ _ (2^(b*n)) ?_) ?_
    · intro k
      have u : mult H.stop k j ≤ 1 := by rw [H.mult_stop]; split; exact Nat.zero_le _; exact ha k j
      exact Nat.le_trans (Nat.mul_le_mul (ih k) u) (Nat.le_of_eq (Nat.mul_one _))
    · rw [List.length_finRange,Nat.mul_succ,Nat.add_comm (b*n),Nat.pow_add]
      exact Nat.mul_le_mul_right _ hd

theorem count_bound (H : Hub A) (ha : Binary A) (hd : d ≤ 2^b)
    {n N : Nat} (hn : n ≤ N) : H.count n < 2^(b*N+1) := by
  cases n with
  | zero => rw [count_zero]; exact Nat.two_pow_pos _
  | succ n =>
    rw [count_product]
    exact Nat.lt_of_le_of_lt (H.product_bound ha hd n _ _)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left b (by omega))))

/-- Polynomial-bit moduli suffice even when the vertex set is exponentially large. -/
theorem modular_iff (H : Hub A) (K : Hub B) (ha : Binary A) (hb : Binary B)
    (hs : max d e ≤ 2^b) :
    Topology.Conjugate A B ↔
      ∀ n, n ≤ max d e → ∀ m, 1 ≤ m → m ≤ b * max d e + 2 →
        H.count n % m = K.count n % m := by
  rw [conjugate_iff H K]
  constructor
  · intro h n hn m _ _
    rw [h n hn]
  · intro h n hn
    exact Residues.exact_of_small (H.count_bound ha (Nat.le_trans (Nat.le_max_left _ _) hs) hn)
      (K.count_bound hb (Nat.le_trans (Nat.le_max_right _ _) hs) hn) (h n hn)

end SFTDimension.Hub

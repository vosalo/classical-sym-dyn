import SFTDimension.Orbit

/-!
The divisor calculation for a transposition of two parallel edges.

The input counts are t n pairs of exchanged orbits of least period n,
and u n orbits of least period n on which the exchange acts by a half turn.
The fixed points of the exchange cancel between the ordinary and twisted
counts. The hypotheses below state the remaining balance and the absence
of half turns at odd periods explicitly. They do not assert that a graph
map has already been counted.

The final result for a labelled periodic system also takes the two
identifications of its sign and phase with these counts as inputs.
-/
namespace SFTDimension.Transpositions
open Periodic

/-! ### Divisor sums -/

/-- At positive n the zero index contributes nothing, since 0 does not divide n. -/
def total (w : Nat → Nat) (n : Nat) : Nat :=
  sumFirst (fun d => if d ∣ n then w d else 0) (n+1)

/-- The multiples of d that are odd multiples contribute to the twist. -/
def oddTotal (w : Nat → Nat) (n : Nat) : Nat :=
  sumFirst (fun d => if d ∣ n ∧ ¬ 2*d ∣ n then w d else 0) (n+1)

private theorem sums_eq {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumFirst f n = sumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem sums_add (f g : Nat → Nat) (n : Nat) :
    sumFirst (fun i => f i + g i) n = sumFirst f n + sumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,sumFirst,ih]
    omega

private theorem truncate {f : Nat → Nat} {k l : Nat} (le : k ≤ l)
    (hz : ∀ i, k ≤ i → f i = 0) : sumFirst f l = sumFirst f k := by
  induction l with
  | zero => rw [show k = 0 by omega]
  | succ l ih =>
    by_cases h : k ≤ l
    · rw [sumFirst,ih h,hz l h,Nat.add_zero]
    · rw [show k = l+1 by omega]

private theorem sums_even (f : Nat → Nat) (hz : ∀ i, f (2*i+1) = 0) (k : Nat) :
    sumFirst f (2*k) = sumFirst (fun i => f (2*i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,sumFirst,sumFirst,hz,Nat.add_zero,ih,sumFirst]

/-- Equality of divisor sums determines each summand at positive indices. -/
theorem total_injective {f g : Nat → Nat}
    (h : ∀ n, 0 < n → total f n = total g n) (n : Nat) (hn : 0 < n) :
    f n = g n := by
  have he := h n hn
  have small : sumFirst (fun i => if i ∣ n then f i else 0) n =
      sumFirst (fun i => if i ∣ n then g i else 0) n := by
    apply sums_eq
    intro i hi
    by_cases hd : i ∣ n
    · have hp : 0 < i := by
        by_cases z : i = 0
        · subst i
          simp at hd
          omega
        · omega
      rw [if_pos hd,if_pos hd,total_injective h i hp]
    · rw [if_neg hd,if_neg hd]
  rw [total,total,sumFirst,sumFirst,small,if_pos (Nat.dvd_refl _),
    if_pos (Nat.dvd_refl _)] at he
  exact Nat.add_left_cancel he
termination_by n
decreasing_by omega

/-! ### Ordinary and twisted periodic-point counts -/

/-- No rotation of exact order two exists on a cycle of odd length. -/
def NoOdd (u : Nat → Nat) : Prop := ∀ n, n % 2 = 1 → u n = 0

/-- After pointwise fixed orbits are cancelled, the left side counts
points with σⁿx = x. The right side counts points with σⁿx = τx.
A half-turn orbit of length 2d contributes exactly when d divides n
but 2d does not. -/
def Balance (t u : Nat → Nat) : Prop :=
  ∀ n, 0 < n → total (fun d => d * (2*t d + u d)) n =
    oddTotal (fun d => 2*d * u (2*d)) n

/-- The excluded even multiples account exactly for the ordinary
half-turn terms. This is the change of variables d ↦ 2d. -/
theorem split_twist {u : Nat → Nat} (odd : NoOdd u) (n : Nat) (hn : 0 < n) :
    oddTotal (fun d => 2*d * u (2*d)) n + total (fun d => d * u d) n =
      total (fun d => 2*d * u (2*d)) n := by
  let f := fun d => if d ∣ n then d * u d else 0
  have hz (i : Nat) : f (2*i+1) = 0 := by
    simp [f,odd (2*i+1) (by omega)]
  have cut : sumFirst f (2*(n+1)) = sumFirst f (n+1) := by
    apply truncate (by omega)
    intro i hi
    have nd : ¬ i ∣ n := fun h => (Nat.not_le.mpr hi) (Nat.le_of_dvd hn h)
    exact if_neg nd
  unfold oddTotal total
  rw [← cut,sums_even f hz,← sums_add]
  apply sums_eq
  intro i _
  unfold f
  by_cases h : 2*i ∣ n
  · have hd : i ∣ n := Nat.dvd_trans (Nat.dvd_mul_left i 2) h
    simp [hd,h]
  · simp [h]

/-- Each exchanged pair at period r, and each orbit already turned at r,
contributes one half-turn orbit at period 2r in the counting recurrence. -/
theorem recurrence {t u : Nat → Nat} (odd : NoOdd u) (bal : Balance t u)
    (r : Nat) (hr : 0 < r) : u (2*r) = t r + u r := by
  have eq (n : Nat) (hn : 0 < n) :
      total (fun d => 2*d * u (2*d)) n = total (fun d => 2*d * (t d + u d)) n := by
    rw [← split_twist odd n hn,← bal n hn]
    unfold total
    rw [← sums_add]
    apply sums_eq
    intro i _
    split
    · change i * (2*t i + u i) + i*u i = 2*i * (t i + u i)
      rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm i 2,
        Nat.mul_assoc 2 i (u i)]
      omega
    · rfl
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*r) (total_injective eq r hr)

/-! ### Sign and phase -/

def parity (m : Nat) : Bool := decide (m % 2 = 1)

theorem parity_add (l m : Nat) : parity (l+m) = (parity l ^^ parity m) := by
  by_cases a : l % 2 = 1 <;> by_cases b : m % 2 = 1 <;>
    simp [parity,a,b] <;> omega

/-- At every positive length the inherited sign equals the parity of the
number of half turns at that length. -/
theorem parity_carry {t u : Nat → Nat} (odd : NoOdd u) (bal : Balance t u)
    (n : Nat) (hn : 0 < n) : carry (fun i => parity (t i)) n = parity (u n) := by
  rw [carry,if_neg (by omega)]
  split
  next even =>
    have hp : 0 < n/2 := by omega
    have hu := recurrence odd bal _ hp
    rw [show 2*(n/2) = n by omega] at hu
    rw [parity_carry odd bal _ hp,hu,Nat.add_comm,parity_add]
  next =>
    rw [odd n (by omega)]
    rfl
termination_by n
decreasing_by omega

/-- The parity of the total of the half turns and all inherited signs is zero. -/
theorem parity_zero {t u : Nat → Nat} (odd : NoOdd u) (bal : Balance t u)
    (n : Nat) (hn : 0 < n) :
    (u n + (carry (fun i => parity (t i)) n).toNat) % 2 = 0 := by
  rw [parity_carry odd bal n hn]
  by_cases h : u n % 2 = 1 <;> simp [parity,h] <;> omega

private theorem turns_mod {n : Nat} (even : n % 2 = 0) (k : Nat) :
    ((n/2)*k) % n = offset n (parity k) := by
  generalize he : n/2 = m
  have hn : n = m*2 := by omega
  rw [hn,Nat.mul_mod_mul_left]
  unfold offset
  by_cases h : k % 2 = 1
  · rw [h,if_pos (by simp [parity,h])]
    omega
  · rw [show k % 2 = 0 by omega,if_neg (by simp [parity,h]),Nat.mul_zero]

/-- If the sign counts the exchanged pairs and the phase counts the half
turns modulo n, the labelled system has zero sign–gyration. -/
theorem sg_zero {a t u : Nat → Nat} (p : System a) (odd : NoOdd u) (bal : Balance t u)
    (signs : ∀ n, 0 < n → sign (p n) = parity (t n))
    (phases : ∀ n, 0 < n → gyration (p n) = ((n/2)*u n) % n)
    (n : Nat) : sg p n = 0 := by
  by_cases hn : 0 < n
  · rw [sg,phases n hn,carry_congr_positive _ _ signs n,parity_carry odd bal n hn]
    by_cases he : n % 2 = 0
    · rw [turns_mod he]
      cases parity (u n) with
      | false => simp [offset]
      | true =>
        change (n/2 + n/2) % n = 0
        rw [show n/2 + n/2 = n by omega,Nat.mod_self]
    · rw [odd n (by omega)]
      simp [parity,offset]
  · have nz : n = 0 := by omega
    subst n
    simp [sg,gyration,phaseSum,offset,carry]

end SFTDimension.Transpositions

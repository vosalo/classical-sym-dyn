import SFTDimension.GapQuotient
import SFTDimension.SignedCharacter

/-!
# Independent simultaneous-only sign–gyration obstructions

At an odd length d, if the lengths 2d and 4d are missing, their
inherited sign is the very same bit. The two equations cannot demand
opposite bits, even when each equation admits its own periodic system.

This file proves the periodic and dimension-character implications for
all lengths and for any finite family. Construction of primitive
matrices with the required characters is separate (see the proof note).
-/
namespace SFTDimension.CoupledObstruction
open Periodic Signed

/-- Each equation is allowed its own commuting periodic permutation system. -/
def Individually (a c : Nat → Nat) : Prop :=
  ∀ n, 2 ≤ n → ∃ p : System a, (∀ j, Commutes (p j)) ∧ sg p n = c n

private theorem at_odd (s : Nat → Bool) {d : Nat} (odd : d % 2 = 1) :
    carry s d = false := by
  rw [carry, if_neg (by omega), if_neg (by omega)]

private theorem at_double (s : Nat → Bool) {d : Nat} (odd : d % 2 = 1) :
    carry s (2*d) = s d := by
  rw [carry, if_neg (by omega), if_pos (by omega), show 2*d/2 = d by omega,
      at_odd s odd, Bool.false_xor]

private theorem at_quadruple (s : Nat → Bool) {d : Nat} (odd : d % 2 = 1)
    (off : s (2*d) = false) : carry s (4*d) = s d := by
  rw [carry, if_neg (by omega), if_pos (by omega), show 4*d/2 = 2*d by omega,
      at_double s odd, off, Bool.xor_false]

/-- Precise obstruction, independent of all other missing lengths. -/
theorem incompatible {a c : Nat → Nat} {d : Nat} (odd : d % 2 = 1)
    (gap₂ : a (2*d) = 0) (gap₄ : a (4*d) = 0)
    (chi₂ : c (2*d) = d) (chi₄ : c (4*d) = 0) : ¬ Feasible a c := by
  rintro ⟨s, legal, equations⟩
  have two := equations (2*d) (by omega) gap₂
  have four := equations (4*d) (by omega) gap₄
  have no : s (2*d) = false := Bool.eq_false_iff.mpr (fun h => by have := legal _ h; omega)
  rw [chi₂, at_double s odd, offset] at two
  rw [chi₄, at_quadruple s odd no, offset] at four
  cases hs : s d <;> rw [hs] at two four <;> simp only [Bool.false_eq_true, if_false, if_true] at two four <;> omega

private theorem single_system (a c : Nat → Nat) (n : Nat) (hn : 2 ≤ n)
    (bound : c n < n) (s : Nat → Bool) (legal : ∀ i, s i = true → 2 ≤ a i)
    (missing : a n = 0 → c n = offset n (carry s n)) :
    ∃ p : System a, (∀ j, Commutes (p j)) ∧ sg p n = c n :=
  ⟨build a c s, fun j => realize_commutes (a j) j (s j) (correction c s j), build_sg a c s legal hn bound missing⟩

/-- Any character row supported at doubles of odd lengths with at least
two orbits passes every single test, irrespective of how many gaps occur. -/
theorem individually_of_support {a c : Nat → Nat}
    (support : ∀ n, 2 ≤ n → c n ≠ 0 → ∃ d, d % 2 = 1 ∧
      n = 2*d ∧ c n = d ∧ 2 ≤ a d) : Individually a c := by
  intro n hn
  by_cases z : c n = 0
  · apply single_system a c n hn (by omega) (fun _ => false)
    · simp
    · intro _
      simp only [z,carry_zero,offset,Bool.false_eq_true,if_false]
  · obtain ⟨d,odd,rfl,cv,haveTwo⟩ := support n hn z
    let s (i : Nat) := decide (i = d)
    apply single_system a c (2*d) hn (by omega) s
    · intro i hi
      have eq : i = d := of_decide_eq_true hi
      rwa [eq]
    · intro _
      simp [cv,at_double s odd,s,offset]

/-- The arithmetic obstruction implies non-realization for the actual
signed character defined on the ordered integral direct limit. -/
theorem not_image {m : Nat} {A : Mat m m} (U : Iso A A) {d : Nat}
    (odd : d % 2 = 1) (g₂ : OrbitCount.count A (2*d) = 0)
    (g₄ : OrbitCount.count A (4*d) = 0)
    (c₂ : chi U (2*d) = d) (c₄ : chi U (4*d) = 0) : ¬ InImage U := by
  intro real
  exact incompatible odd g₂ g₄ c₂ c₄
    (Decision.feasible_of_match (Signed.factorization A U real))

/-- A family with these two types of coordinates distinguishes all its
members modulo the dimension-representation image. Neither the order of
composition nor any additional positive realization theorem is assumed.
The map from subsets to ordered automorphisms is a supplied construction. -/
theorem separate {m r : Nat} {A : Mat m m} (d : Fin r → Nat)
    (U : (Fin r → Bool) → Iso A A)
    (odd : ∀ i, d i % 2 = 1)
    (g₂ : ∀ i, OrbitCount.count A (2*d i) = 0)
    (g₄ : ∀ i, OrbitCount.count A (4*d i) = 0)
    (c₂ : ∀ b i, chi (U b) (2*d i) = if b i then d i else 0)
    (c₄ : ∀ b i, chi (U b) (4*d i) = 0)
    {b c : Fin r → Bool} (h : InImage (remove (U b) (U c))) : b = c := by
  funext i
  by_cases eq : b i = c i
  · exact eq
  exfalso
  have ne := eq
  have h₂ : chi (remove (U b) (U c)) (2*d i) = d i := by
    rw [chi_sub _ _ (by have := odd i; omega),c₂,c₂]
    have hp : d i < 2*d i := by have := odd i; omega
    cases hb : b i <;> cases hc : c i <;> simp_all only [Bool.false_eq_true, if_false, if_true]
    · contradiction
    · rw [show 0 + 2*d i - d i = d i by omega, Nat.mod_eq_of_lt hp]
    · rw [Nat.sub_zero, Nat.add_mod_right,Nat.mod_eq_of_lt hp]
    · contradiction
  have h₄ : chi (remove (U b) (U c)) (4*d i) = 0 := by
    rw [chi_sub _ _ (by have := odd i; omega),c₄,c₄]
    simp
  exact not_image _ (odd i) (g₂ i) (g₄ i) h₂ h₄ h

end SFTDimension.CoupledObstruction

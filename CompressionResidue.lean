import CompressionCongruence
import Mathlib.Tactic.Ring

/-! # Representatives and units for the local corrections

All modular arguments take place in the localized ring itself. A finite
set of residue codes suffices, without building quotient-ring instances.
-/

namespace SFTDimension.Compression

variable {O R A : Type*} [CommRing O] [CommRing R]

/-- Every element of the target can be written over a denominator from
the source that becomes a unit. -/
def Fractions (i : O →+* R) :=
  ∀ x : R, ∃ a b : O, IsUnit (i b) ∧ x * i b = i a

private theorem repetition [Finite A] (f : ℕ → A) :
    ∃ n k : ℕ, f (n+k+1) = f n := by
  by_contra no
  have asc (m n : ℕ) (hm : m < n) (eq : f m = f n) : False := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hm
    exact no ⟨m,k,eq.symm⟩
  apply Infinite.not_finite (α := ℕ)
  apply Finite.of_injective f
  intro m n e
  rcases lt_trichotomy m n with h|h|h
  · exact (asc m n h e).elim
  · exact h
  · exact (asc n m h e.symm).elim

/-- A localization of a finite ring is a quotient. Powers of a denominator
repeat among the finite codes, and the denominator can be cancelled in R. -/
theorem finite_lift [Finite A] {i : O →+* R} (frac : Fractions i) (q : R)
    (code : O → A) (valid : ∀ a b, code a = code b → q ∣ i a - i b) (x : R) :
    ∃ z : O, q ∣ i z - x := by
  obtain ⟨a,b,unit,e⟩ := frac x
  obtain ⟨n,k,h⟩ := repetition (fun j => code (b^j))
  have hd := valid _ _ h
  rw [map_pow, map_pow, Nat.add_assoc, pow_add, ← mul_one (i b ^ n)] at hd
  have ht : q ∣ i b ^ (k+1) - 1 := by
    apply (unit.pow n).dvd_mul_left.mp
    rw [mul_sub]
    simpa only [mul_one] using hd
  refine ⟨a*b^k,?_⟩
  rw [map_mul,map_pow, ← e, mul_assoc, ← pow_succ', ← mul_one x, mul_one]
  simpa only [mul_sub, mul_one] using dvd_mul_of_dvd_right ht x

/-- Keep the output in a prescribed representative list, with one
extra option q to replace a zero representative. -/
theorem finite_lift_ne_zero [Finite A] {i : O →+* R} (frac : Fractions i)
    {q : ℕ} (hq : (q : R) ≠ 0) (code : O → A) (rep : A → O)
    (valid : ∀ a b, code a = code b → (q:R) ∣ i a - i b)
    (repr : ∀ a, (q:R) ∣ i (rep (code a)) - i a) (x : R) :
    ∃ z : O, (z = q ∨ ∃ j, z = rep j) ∧ i z ≠ 0 ∧ (q:R) ∣ i z - x := by
  obtain ⟨z,hz⟩ := finite_lift frac (q:R) code valid x
  have hr := dvd_add (repr z) hz
  rw [sub_add_sub_cancel] at hr
  by_cases zero : i (rep (code z)) = 0
  · refine ⟨(q:O),Or.inl rfl,by rw [map_natCast]; exact hq,?_⟩
    rw [zero,zero_sub] at hr
    rw [map_natCast,sub_eq_add_neg]
    exact dvd_add (dvd_refl _) hr
  · exact ⟨rep (code z),Or.inr ⟨_,rfl⟩,zero,hr⟩

/-- No maximal ideal theory is required. Descend on an ordinary positive
integer multiple of u, removing common factors with B until it is a unit. -/
theorem unit_of_relative [IsDomain R] [CharZero R] {B : ℕ} {u : R}
    (loc : ∀ m : ℕ, Nat.Coprime m B → IsUnit (m:R))
    (near : (B:R) ∣ u - 1) (n : ℕ) (hn : 0 < n) (hm : u ∣ (n:R)) : IsUnit u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Nat.Coprime n B
    · exact isUnit_of_dvd_unit hm (loc n h)
    let p := n.gcd B
    have hp : 1 < p :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(Nat.gcd_pos_of_pos_left B hn).ne',h⟩
    obtain ⟨m,he⟩ := Nat.gcd_dvd_left n B
    change n = p * m at he
    have hmpos : 0 < m := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e, Nat.mul_zero] at he
      exact hn.ne' he
    have hlt : m < n := by
      rw [he]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp hmpos
    apply ih m hlt hmpos
    have pB : (p:R) ∣ (B:R) := by
      obtain ⟨r,er⟩ := Nat.gcd_dvd_right n B
      exact ⟨(r:R),by rw [← Nat.cast_mul]; exact congrArg Nat.cast er⟩
    obtain ⟨v,hv⟩ := hm
    have hpm : (p:R) * (m:R) = u * v := by rw [← Nat.cast_mul, ← he, hv]
    have pv : (p:R) ∣ v := by
      have hw : (p:R) ∣ u * v := ⟨(m:R),hpm.symm⟩
      have hh := dvd_sub hw (dvd_mul_of_dvd_left (dvd_trans pB near) v)
      simpa only [sub_mul,one_mul,sub_sub_cancel] using hh
    obtain ⟨w,rfl⟩ := pv
    refine ⟨w,mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (show 0 < p by omega))) ?_⟩
    rw [hpm,mul_left_comm u]

section Digits
variable {ι : Type*} [Fintype ι]

/-- Every digit is explicitly less than q. -/
def digits (q : ℕ) (hq : 0 < q) (coord : O → ι → ℤ) (a : O) (j : ι) : Fin q :=
  ⟨(coord a j % (q:ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne')).mpr
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq))⟩

def expand (basis : ι → O) {q : ℕ} (d : ι → Fin q) : O :=
  ∑ j, ((d j).val : O) * basis j

/-- Bounded ordinary integral coordinates for a nonzero representative.
The only exceptional representative needed is the modulus itself. -/
theorem small_lift [CharZero R] {i : O →+* R} (frac : Fractions i)
    (basis : ι → O) (coord : O → ι → ℤ)
    (span : ∀ a, ∑ j, ((coord a j : ℤ) : O) * basis j = a)
    {q : ℕ} (hq : 0 < q) (x : R) :
    ∃ z : O, (z = q ∨ ∃ d : ι → Fin q, z = expand basis d) ∧ i z ≠ 0 ∧ (q:R) ∣ i z - x := by
  let code := digits q hq coord
  have hr (a : O) : (q:R) ∣ i (expand basis (code a)) - i a := by
    conv_rhs => rhs; rw [← span a]
    rw [expand,map_sum,map_sum,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [map_mul,map_mul,← sub_mul,map_natCast,map_intCast]
    apply dvd_mul_of_dvd_left
    have dd := Int.cast_dvd_cast (α := R) (q:ℤ) (coord a j % (q:ℤ) - coord a j)
      Int.dvd_emod_sub_self
    have he : (((code a j).val : ℕ) : ℤ) = coord a j % (q:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne')
    rwa [Int.cast_sub,← he,Int.cast_natCast,Int.cast_natCast] at dd
  refine finite_lift_ne_zero frac (Nat.cast_ne_zero.mpr hq.ne') code (expand basis) ?_ hr x
  intro a b he
  have tmp := dvd_sub (hr b) (hr a)
  rwa [he,sub_sub_sub_cancel_left] at tmp

/-- Write a = d y and b = d / y. The chosen numerator z represents
γ = z/d. The equality i z = u a says γ/y = u. The integer-multiple
hypothesis holds when an inverse in the fraction field can be cleared
with an ordinary nonzero integer. -/
theorem relative_representative [IsDomain R] [CharZero R]
    {i : O →+* R} (frac : Fractions i)
    (basis : ι → O) (coord : O → ι → ℤ)
    (span : ∀ a, ∑ j, ((coord a j : ℤ) : O) * basis j = a)
    (clear : ∀ z, i z ≠ 0 → ∃ n : ℕ, 0 < n ∧ i z ∣ (n:R))
    {d c B : ℕ} (hd : 0 < d) (hc : 0 < c) (hB : 0 < B)
    (loc : ∀ m : ℕ, Nat.Coprime m B → IsUnit (m:R))
    {a b : R} (hab : a*b = (d:R)^2) :
    ∃ z : O, (z = ↑(d^2*c^2*B) ∨ ∃ t : ι → Fin (d^2*c^2*B), z = expand basis t) ∧
      i z ≠ 0 ∧ ∃ u : Rˣ, i z = ↑u * a ∧ (c:R)^2 * B ∣ (u:R) - 1 := by
  have hq : 0 < d^2*c^2*B := Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hc)) hB
  obtain ⟨z,hsmall,hz,w,he⟩ := small_lift frac basis coord span hq a
  refine ⟨z,?_,hz,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_pow] using hsmall
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← hab] at he
  let u := 1 + (c:R)^2 * B * (b*w)
  have hu : i z = u * a := by
    rw [sub_eq_iff_eq_add.mp he]
    dsimp [u]
    ring
  have hnear : (c:R)^2 * B ∣ u - 1 :=
    ⟨b*w,by dsimp [u]; rw [add_sub_cancel_left]⟩
  obtain ⟨n,hn,hzn⟩ := clear z hz
  have hun : u ∣ (n:R) := dvd_trans ⟨a,hu⟩ hzn
  have unit := unit_of_relative loc (dvd_trans (dvd_mul_left _ _) hnear) n hn hun
  exact ⟨unit.unit,hu,hnear⟩

end Digits

end SFTDimension.Compression

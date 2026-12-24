import Std

/-!
§§4–5 of the complexity draft. We verify the common modulus for
integer-valued binomial expressions in signed entries. We also bound the
number of trial half-edge words after taking small positive representatives.

The conversion of the actual edge cocycle to a sum of pattern counts,
and the cost of obtaining the signed path itself, are separate problems.
-/

namespace SFTDimension.LocalCost

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_dvd {k n : Nat} (h : k ≤ n) : fact k ∣ fact n := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    rw [this]
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases h' : k = n+1
    · rw [h']
      exact Nat.dvd_refl _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Falling factorial on *all* integers, including negative entries. -/
def fall (z : Int) : Nat → Int
  | 0 => 1
  | n+1 => z * fall (z-1) n

theorem fall_next (z : Int) (n : Nat) :
    fall z (n+1) = (z - n) * fall z n := by
  induction n generalizing z with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall, ih, Int.natCast_succ]
    conv => rhs; rw [fall]
    grind

theorem fall_step (z : Int) (n : Nat) :
    fall (z+1) (n+1) - fall z (n+1) = ↑(n+1) * fall z n := by
  rw [fall_next z n, fall, Int.add_sub_cancel]
  grind

/-- Two directions of the finite-difference recursion prove exact
division even on signed inputs. -/
theorem fact_dvd_fall (n : Nat) (z : Int) : (fact n : Int) ∣ fall z n := by
  induction n generalizing z with
  | zero => simp [fall, fact]
  | succ n ih =>
    have step (x : Int) :
        (fact (n+1) : Int) ∣ fall (x+1) (n+1) - fall x (n+1) := by
      rw [fall_step, fact, Int.natCast_mul]
      exact Int.mul_dvd_mul_left _ (ih _)
    have base : (fact (n+1) : Int) ∣ fall 0 (n+1) := by simp [fall]
    have pos (k : Nat) : (fact (n+1) : Int) ∣ fall k (n+1) := by
      induction k with
      | zero => exact base
      | succ k hk =>
        have hd := Int.dvd_add (step k) hk
        rw [Int.sub_add_cancel] at hd
        exact hd
    have neg (k : Nat) : (fact (n+1) : Int) ∣ fall (-↑k) (n+1) := by
      induction k with
      | zero => exact base
      | succ k hk =>
        have hd := step (-↑(k+1))
        rw [show -(↑(k+1) : Int) + 1 = -↑k by omega] at hd
        have h := Int.dvd_sub hk hd
        rw [Int.sub_sub_self] at h
        exact h
    cases z with
    | ofNat k => exact pos k
    | negSucc k => exact neg (k+1)

/-- The generalized binomial coefficient, computed by exact division. -/
def binom (z : Int) (n : Nat) : Int := fall z n / (fact n : Int)

theorem binom_spec (z : Int) (n : Nat) : (fact n : Int) * binom z n = fall z n :=
  Int.mul_ediv_cancel' (fact_dvd_fall _ _)

theorem binom_step (z : Int) (k : Nat) :
    binom (z+1) (k+1) = binom z (k+1) + binom z k := by
  have hp := Int.natCast_pos.mpr (fact_pos (k+1))
  apply Int.eq_of_mul_eq_mul_left (by omega : (fact (k+1) : Int) ≠ 0)
  rw [Int.mul_add, binom_spec, binom_spec, fact, Int.natCast_mul, Int.mul_assoc, binom_spec]
  have h := fall_step z k
  omega

/-! A weak order type with k distinct classes at one pair of
endpoints is instantiated by choosing labels for these classes, from
largest to smallest. The recursion below enumerates just such choices.
It gives a counting interpretation for every nonnegative input. -/

def Descends : Nat → List Nat → Prop
  | _, [] => True
  | n, i :: is => i < n ∧ Descends i is

def choices (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range n).flatMap (fun i => (choices i k).map (i :: ·))

theorem mem_choices {n k : Nat} {xs : List Nat} :
    xs ∈ choices n k ↔ xs.length = k ∧ Descends n xs := by
  induction k generalizing n xs with
  | zero => cases xs <;> simp [choices, Descends]
  | succ k ih =>
    cases xs with
    | nil => simp [choices]
    | cons i is =>
      simp [choices, Descends, ih]
      grind

theorem choices_step (n k : Nat) : choices (n+1) (k+1) =
    choices n (k+1) ++ (choices n k).map (n :: ·) := by
  simp [choices, List.range_succ, List.flatMap_append]

theorem choices_nodup (n k : Nat) : (choices n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [choices]
  | succ n ih =>
    cases k with
    | zero => simp [choices]
    | succ k =>
      rw [choices_step, List.nodup_append]
      refine ⟨ih _, ?_, ?_⟩
      · simpa [List.Nodup, List.pairwise_map] using (ih k)
      · intro x hx y hy he
        obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
        subst x
        have h := (mem_choices.mp hx).2
        simp [Descends] at h

theorem choices_count (n k : Nat) : ((choices n k).length : Int) = binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choices, binom, fall, fact]
  | succ n ih =>
    cases k with
    | zero => simp [choices, binom, fall, fact]
    | succ k =>
      rw [choices_step, List.length_append, List.length_map, Int.natCast_add,
        ih, ih, Int.natCast_succ, binom_step]


theorem mul_congr {m x y u v : Int} (h : m ∣ x - y) (k : m ∣ u - v) :
    m ∣ x*u - y*v := by
  rw [show x*u - y*v = (x-y)*u + y*(u-v) by grind]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h) (Int.dvd_mul_of_dvd_right k)

theorem fall_congr {m x y : Int} (h : m ∣ x - y) (k : Nat) :
    m ∣ fall x k - fall y k := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall_next x, fall_next y]
    exact mul_congr (by rw [show x - ↑k - (y - ↑k) = x - y by omega]; exact h) ih

/-- Cancel the factorial *after* comparing the integral numerators.
No assumption of coprimality with the target modulus is needed. -/
theorem binom_congr {j d k : Nat} {x y : Int} (hk : k ≤ d)
    (h : (↑(j * fact d) : Int) ∣ x - y) :
    (j : Int) ∣ binom x k - binom y k := by
  have hd : (↑(fact k * j) : Int) ∣ ↑(j * fact d) := by
    rw [Nat.mul_comm (fact k), Int.ofNat_dvd]
    exact Nat.mul_dvd_mul_left j (fact_dvd hk)
  have he := Int.dvd_trans hd (fall_congr h k)
  rw [Int.natCast_mul, ← binom_spec x, ← binom_spec y, ← Int.mul_sub] at he
  have hpos := Int.natCast_pos.mpr (fact_pos k)
  exact (Int.mul_dvd_mul_iff_left (by omega : (fact k : Int) ≠ 0)).mp he

/-- Finite sums and products of binomial counts with integer weights.
Only each individual binomial order needs a bound. Thus a bound on
total pattern degree suffices, even if an entry occurs repeatedly. -/
inductive Pattern (ι : Type) (d : Nat)
  | const (z : Int)
  | count (i : ι) (k : Nat) (hk : k ≤ d)
  | add (a b : Pattern ι d)
  | mul (a b : Pattern ι d)

variable {ι : Type} {d j b : Nat}

def Pattern.eval (x : ι → Int) : Pattern ι d → Int
  | .const z => z
  | .count i k _ => binom (x i) k
  | .add a c => a.eval x + c.eval x
  | .mul a c => a.eval x * c.eval x

theorem Pattern.congr (p : Pattern ι d) {x y : ι → Int}
    (h : ∀ i, (↑(j * fact d) : Int) ∣ x i - y i) :
    (j : Int) ∣ p.eval x - p.eval y := by
  induction p with
  | const z => simp [eval]
  | count i k hk => exact binom_congr hk (h i)
  | add a c ha hc =>
    simp only [eval]
    rw [show a.eval x + c.eval x - (a.eval y + c.eval y) =
        (a.eval x - a.eval y) + (c.eval x - c.eval y) by omega]
    exact Int.dvd_add ha hc
  | mul a c ha hc => exact mul_congr ha hc

/-- Positive lift of an entry, including zero and negative entries. -/
def lift (b : Nat) (z : Int) : Int := (z-1) % (b : Int) + 1

theorem lift_bounds (hb : 0 < b) (z : Int) : 1 ≤ lift b z ∧ lift b z ≤ (b : Int) := by
  have hl := Int.emod_nonneg (z-1) (by omega : (b : Int) ≠ 0)
  have hu := Int.emod_lt_of_pos (z-1) (Int.natCast_pos.mpr hb)
  unfold lift
  omega

theorem lift_dvd (b : Nat) (z : Int) : (b : Int) ∣ z - lift b z := by
  refine ⟨(z-1) / (b : Int), ?_⟩
  have h := Int.emod_add_mul_ediv (z-1) b
  unfold lift
  omega

/-- One simultaneous modulus for *all* positive lengths through J. It
also works with repetitions in the tested list. -/
def modulus (J : Nat) : Nat := fact J * fact (4*J)

theorem modulus_pos (J : Nat) : 0 < modulus J :=
  Nat.mul_pos (fact_pos _) (fact_pos _)

theorem modulus_dvd {J : Nat} (hj : 0 < j) (hJ : j ≤ J) :
    j * fact (4*j) ∣ modulus J := by
  have h : j ∣ fact j := by
    cases j with
    | zero => omega
    | succ k => exact Nat.dvd_mul_right _ _
  exact Nat.mul_dvd_mul (Nat.dvd_trans h (fact_dvd hJ))
    (fact_dvd (Nat.mul_le_mul_left 4 hJ))

theorem fact_bound {k n : Nat} (h : k ≤ n) : fact k ≤ 2 ^ (n*k) := by
  induction k with
  | zero => simp [fact]
  | succ k ih =>
    rw [fact, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (k+1)]
    exact Nat.mul_le_mul (ih (by omega)) (Nat.le_trans h (Nat.le_of_lt Nat.lt_two_pow_self))

theorem modulus_bound (J : Nat) : modulus J ≤ 2 ^ (17 * J^2) := by
  have h := Nat.mul_le_mul (fact_bound (Nat.le_refl J)) (fact_bound (Nat.le_refl (4*J)))
  rw [← Nat.pow_add, show J*J + (4*J)*(4*J) = 17 * J^2 by grind] at h
  exact h

theorem modulus_log2 (J : Nat) : (modulus J).log2 ≤ 17 * J^2 := by
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (Nat.ne_of_gt (modulus_pos J))).mpr
  exact Nat.lt_of_le_of_lt (modulus_bound J)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- The coefficient of a path term can encode its traversal sign.
The expression and its entry array can differ for every edge. -/
structure Term (ι : Type) (j : Nat) where
  weight : Int
  expr : Pattern ι (4*j)
  entries : ι → Int

def pathSum (f : Int → Int) : List (Term ι j) → Int
  | [] => 0
  | t :: ts => t.weight * t.expr.eval (f ∘ t.entries) + pathSum f ts

theorem pathSum_congr {J : Nat} (hj : 0 < j) (hJ : j ≤ J) (ts : List (Term ι j)) :
    pathSum id ts % (j : Int) = pathSum (lift (modulus J)) ts % (j : Int) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  induction ts with
  | nil => simp [pathSum]
  | cons t ts ih =>
    have he : (j : Int) ∣ t.expr.eval (id ∘ t.entries) -
        t.expr.eval (lift (modulus J) ∘ t.entries) :=
      t.expr.congr (fun i =>
        Int.dvd_trans (Int.ofNat_dvd.mpr (modulus_dvd hj hJ)) (lift_dvd _ _))
    have hw := Int.dvd_mul_of_dvd_right (b := t.weight) he
    rw [Int.mul_sub] at hw
    simp only [pathSum]
    rw [show ∀ a b c d : Int, a+b-(c+d) = (a-c)+(b-d) by intros; omega]
    exact Int.dvd_add hw ih

/-! Trial words. Use the source vertex and the zero-based parallel
label for each half-edge. The next source vertex specifies its target,
including cyclic wraparound. The two sides can both use indices below
a common vertex bound v since the starting side and parity specify
the side. We deliberately enumerate a superset, ignoring adjacency,
parity, primitivity and canonical rotation. -/

variable {α β : Type}

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_pairs {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs]

theorem length_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  simp only [pairs, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat]

abbrev Word := List (Nat × Nat)

def letters (v b : Nat) : List (Nat × Nat) :=
  pairs (List.range v) (List.range b)

/-- A list covering the empty word and all words of at most n half-edges. -/
def through (v b : Nat) : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (pairs (letters v b) (through v b n)).map (fun p => p.1 :: p.2)

theorem mem_through {v b n : Nat} {w : Word} :
    w ∈ through v b n ↔ w.length ≤ n ∧ ∀ p ∈ w, p.1 < v ∧ p.2 < b := by
  induction n generalizing w with
  | zero => cases w <;> simp [through]
  | succ n ih =>
    cases w with
    | nil => simp [through]
    | cons p w =>
      rcases p with ⟨i,k⟩
      simp [through, mem_pairs, letters, ih]
      grind

/-- At each position, store the signed entry for its endpoints
in addition to the source vertex and chosen label. -/
structure Trial where
  src : Nat
  label : Nat
  entry : Int

def encode (w : List Trial) : Word := w.map (fun p => (p.src,p.label))

def Fits (v b : Nat) (w : List Trial) : Prop :=
  ∀ p ∈ w, p.src < v ∧ (p.label : Int) < lift b p.entry

theorem covers {v n : Nat} (hb : 0 < b) {w : List Trial} (hlen : w.length ≤ n)
    (hw : Fits v b w) : encode w ∈ through v b n := by
  apply mem_through.mpr
  refine ⟨by simpa [encode], ?_⟩
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  have ⟨hv, hl⟩ := hw a ha
  have hu := (lift_bounds hb a.entry).2
  exact ⟨hv, show a.label < b by omega⟩

/-- Ordered pairs, including distinct lengths, for inversion tests. -/
def trials (v J : Nat) : List (Word × Word) :=
  let ws := through v (modulus J) (2*J)
  pairs ws ws

theorem trials_cover {v J : Nat} {x y : List Trial}
    (hx : x.length ≤ 2*J) (hy : y.length ≤ 2*J)
    (fx : Fits v (modulus J) x) (fy : Fits v (modulus J) y) :
    (encode x, encode y) ∈ trials v J :=
  mem_pairs.mpr ⟨covers (modulus_pos J) hx fx, covers (modulus_pos J) hy fy⟩

/-- The extra symbol accounts for stopping at any earlier length. -/
theorem through_bound (v b n : Nat) :
    (through v b n).length ≤ (v*b+1)^n := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    simp only [through, List.length_cons, List.length_map, length_pairs,
      letters, List.length_range]
    rw [Nat.pow_succ, Nat.mul_comm ((v*b+1)^n), Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (Nat.succ_pos _))

theorem letters_bound (v J : Nat) :
    v * modulus J + 1 ≤ 2 ^ (v + 17 * J^2 + 1) := by
  have h := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := v))) (modulus_bound J)
  rw [← Nat.pow_add] at h
  have hp := Nat.pow_pos (n := v + 17 * J^2) (by decide : 0 < 2)
  rw [Nat.pow_succ]
  omega

/-- A single exponential in polynomially bounded v and J, independent
of the magnitudes of the original signed entries. This counts actual
list entries, so no uniqueness assumption on the enumeration is needed. -/
theorem trials_bound (v J : Nat) :
    (trials v J).length ≤ 2 ^ (4 * J * (v + 17 * J^2 + 1)) := by
  have h := Nat.le_trans (through_bound v (modulus J) (2*J))
    (Nat.pow_le_pow_left (letters_bound v J) (2*J))
  rw [← Nat.pow_mul] at h
  have h' := Nat.mul_le_mul h h
  rw [← Nat.pow_add,
    show (v + 17 * J^2 + 1) * (2*J) + (v + 17 * J^2 + 1) * (2*J) =
      4 * J * (v + 17 * J^2 + 1) by grind] at h'
  simp only [trials, length_pairs]
  exact h'

end SFTDimension.LocalCost

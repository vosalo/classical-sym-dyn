import SFTDimension.AutomaticBound
import SFTDimension.SingleLag

/-!
Numerical part of the uniform lag argument, §§10–11.

Numerical estimates for the one-sided argument in the manuscript.
It provides the proposed bound, arithmetic lemmas for the contraction
argument and the candidate Boolean function. It contains no claim of
an unconditional correctness proof. The lattice replacement and
realization theorems remain to be formalized.
-/
namespace SFTDimension.UniformSignedLag

open ArithMixReduce Signed Signed.Effective Topology

/-- Successive height allowances. The iteration count is constant. -/
def allowance (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => (allowance w n)^64

def height (d a : Nat) := 2 ^ allowance (20 + d + 1 + a.log2) 100

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

/-- Current signed matrix, orientation and residues through b. -/
def vertices (d H b : Nat) := 2*(d+1)*(2*H+1)^(d^2)*factorial b

def exponent (d : Nat) := 2*d^2

def magnitude (d a : Nat) := (d*a)^exponent d

/-- The factor height R = (d*H)^V never has to be evaluated. -/
def rounds (d C H V : Nat) := 2 + 2*(d+C+(d+H)*V)

def burn (d C H V : Nat) := C * rounds d C H V

def lag (d a b : Nat) :=
  let H := height d a
  let V := vertices d H b
  V + 2 * exponent d * burn d (magnitude d a) H V

/-- The two-term binomial estimate gives a factor of two in C steps. -/
theorem one_block (r : Nat) :
    2 * r^(r+1) ≤ (r+1)^(r+1) := by
  have t := AutomaticBound.first_two r 1 r
  rw [Nat.mul_one] at t
  calc
    2 * r^(r+1) = (2*r)*r^r := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ (r+(r+1))*r^r := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (r+1)^(r+1) := t

theorem many_blocks {C : Nat} (hc : 0 < C) (j : Nat) :
    2^j * (C-1)^(C*j) ≤ C^(C*j) := by
  have step : 2 * (C-1)^C ≤ C^C := by
    have t := one_block (C-1)
    rw [Nat.sub_add_cancel hc] at t
    exact t
  have h := Nat.pow_le_pow_left step j
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
  exact h

private theorem coarse (a b : Nat) : a*b ≤ 2^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_of_lt Nat.lt_two_pow_self)

theorem factor_bound (d C H V : Nat) :
    d*C*(d*H)^V ≤ 2^(d+C+(d+H)*V) := by
  rw [Nat.pow_add 2 (d+C), Nat.pow_mul]
  exact Nat.mul_le_mul (coarse d C) (Nat.pow_le_pow_left (coarse d H) V)

theorem guard (d C H V : Nat) :
    2*(d*C*(d*H)^V)^2 < 2 ^ rounds d C H V := by
  let m := d+C+(d+H)*V
  have h : d*C*(d*H)^V ≤ 2^m := factor_bound d C H V
  calc
    2*(d*C*(d*H)^V)^2 ≤ 2*(2^m)^2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)
    _ = 2^(m*2+1) := by rw [Nat.pow_succ 2 (m*2), Nat.pow_mul 2 m 2, Nat.mul_comm]
    _ < 2 ^ rounds d C H V := by
      apply Nat.pow_lt_pow_right (by decide : 1 < (2:Nat))
      change m*2+1 < 2+2*m
      omega

/-- The strict inequality used to exclude a bad column. All denominators
have been cleared, so this also handles C = 1. -/
theorem damping (d C H V : Nat) (hc : 0 < C) :
    2*(d*C*(d*H)^V)^2 * (C-1)^burn d C H V < C^burn d C H V := by
  have h := many_blocks hc (rounds d C H V)
  change 2^rounds d C H V * (C-1)^burn d C H V ≤ C^burn d C H V at h
  by_cases z : (C-1)^burn d C H V = 0
  · rw [z, Nat.mul_zero]
    exact Nat.pow_pos hc
  have u := Nat.mul_le_mul_right ((C-1)^burn d C H V)
    (Nat.succ_le_of_lt (guard d C H V))
  rw [Nat.succ_mul] at u
  have combined := Nat.le_trans u h
  omega

/-- A ratio range encoded by a nonnegative numerator and positive denominator.
The one-step inequality comes from the common part of the row weights.
This lemma iterates it without choosing a common denominator for all times. -/
theorem range_iter (x y : Nat → Nat) (C R : Nat)
    (yp : ∀ i, 0 < y i) (start : x 0 ≤ 2*R*y 0)
    (step : ∀ i, C*x (i+1)*y i ≤ (C-1)*x i*y (i+1)) (k : Nat) :
    C^k*x k ≤ (C-1)^k*(2*R)*y k := by
  induction k with
  | zero => simpa only [Nat.pow_zero, Nat.one_mul] using start
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (yp k)
    calc
      y k * (C^(k+1)*x (k+1)) =
          C^k * (C*x (k+1)*y k) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ C^k * ((C-1)*x k*y (k+1)) := Nat.mul_le_mul_left _ (step k)
      _ = ((C-1)*y (k+1))*(C^k*x k) := by ac_rfl
      _ ≤ ((C-1)*y (k+1))*((C-1)^k*(2*R)*y k) := Nat.mul_le_mul_left _ ih
      _ = y k * ((C-1)^(k+1)*(2*R)*y (k+1)) := by rw [Nat.pow_succ]; ac_rfl

/-- A bad column would simultaneously satisfy the range bound and the
reverse-factor lower bound. This is the numerical contradiction. -/
theorem no_bad_column (d C H V x y : Nat) (hc : 0 < C) (hy : 0 < y)
    (upper : C^burn d C H V*x ≤ (C-1)^burn d C H V*(2*(d*H)^V)*y)
    (lower : y ≤ (d*C)^2*(d*H)^V*x) : False := by
  let k := burn d C H V
  let R := (d*H)^V
  have h : C^k*y ≤ 2*(d*C*R)^2*(C-1)^k*y := by
    calc
      C^k*y ≤ C^k*((d*C)^2*R*x) := Nat.mul_le_mul_left _ lower
      _ = ((d*C)^2*R)*(C^k*x) := by ac_rfl
      _ ≤ ((d*C)^2*R)*((C-1)^k*(2*R)*y) := Nat.mul_le_mul_left _ upper
      _ = 2*(d*C*R)^2*(C-1)^k*y := by rw [Nat.mul_pow (d*C) R, Nat.pow_two R]; ac_rfl
  rw [Nat.mul_comm (C^k) y, Nat.mul_comm _ y] at h
  exact Nat.not_lt_of_le (Nat.le_of_mul_le_mul_left h hy) (damping d C H V hc)

/-- Proposed single-lag test. No matrix search is invoked by this file. -/
def boxLag (i j c : Nat) :=
  let d := max 2 (max i j)
  lag d (max 1 c) (exponent d)

def candidate {i j : Nat} (X : Mat i i) (Y : Mat j j) : Bool :=
  SingleLag.check X Y (boxLag i j (max (cap X) (cap Y)))

/-- Unconditional meaning of a positive test in the existing library.
Realization of this isomorphism by a conjugacy is a separate theorem. -/
theorem accepted {i j : Nat} {X : Mat i i} {Y : Mat j j}
    (hx : Primitive X) (hy : Primitive Y) (h : candidate X Y = true) :
    ∃ U : Iso X Y, Compatible U := by
  unfold candidate at h
  rw [SingleLag.check_eq hx hy] at h
  exact (LagModulus.eventual hx hy).mp ⟨_,h⟩

end SFTDimension.UniformSignedLag

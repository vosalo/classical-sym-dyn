import SFTDimension.Rectangle
/-!
A single reserve policy for the common supplier in §5 of SFT-first-isomorphism.
Indices on the streams are *actual* positive edge lengths. We work with a
rational growth rate u/v and integer inequalities, without spectral theory.
-/
namespace SFTDimension.Supply

/-- Count arrivals by the length of the last loop. -/
def conv (A x : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => conv A x n i + if i+1 ≤ n then A (i+1) * x (n-(i+1)) else 0

def mass (A : Nat → Nat) (u v D : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => mass A u v D i + A (i+1) * v^(i+1) * u^(D-(i+1))

/-- The supercriticality inequality is the cleared-denominator version
of evaluating the finite loop polynomial at v/u. We keep a consecutive
pair of loops as in the draft. -/
structure Family where
  A : Nat → Nat
  D : Nat
  u : Nat
  v : Nat
  pos : 0 < v
  rate : v < u
  rich : u^D < mass A u v D D
  consec : Nat
  pair : 0 < consec ∧ consec+1 ≤ D ∧ 0 < A consec ∧ 0 < A (consec+1)

theorem conv_congr {x y : Nat → Nat} (A : Nat → Nat) (n D)
    (h : ∀ i, i < n → x i = y i) : conv A x n D = conv A y n D := by
  induction D with
  | zero => rfl
  | succ i ih =>
    rw [conv,conv,ih]
    split
    · rw [h _ (by omega)]
    · rfl

theorem conv_term (A x : Nat → Nat) (n D i) (hi : 0 < i)
    (hd : i ≤ D) (hn : i ≤ n) : A i * x (n-i) ≤ conv A x n D := by
  induction D with
  | zero => omega
  | succ d ih =>
    rw [conv]
    by_cases h : i = d+1
    · subst i; rw [if_pos hn]; omega
    · have := ih (by omega); omega

namespace Family
variable (F : Family) (seed : Nat)

def s := mass F.A F.u F.v F.D F.D

theorem up : 0 < F.u := Nat.lt_trans F.pos F.rate
theorem sp : 0 < F.s := Nat.lt_trans (Nat.pow_pos F.up) F.rich

/-- Reserve floor(arrivals/(s+1)). Every positive arrival still has a
descendant, and no global switch time or target amplitude is needed. -/
def spend (a : Nat) := a - a / (F.s+1)

def x (n : Nat) : Nat :=
  F.spend ((if n = seed then 1 else 0) +
    conv F.A (fun i => if _h : i < n then x i else 0) n F.D)
termination_by n
decreasing_by assumption

def arrivals (n : Nat) :=
  (if n = seed then 1 else 0) + conv F.A (F.x seed) n F.D

def saved (n : Nat) := F.arrivals seed n / (F.s+1)

theorem split (n : Nat) : F.x seed n + F.saved seed n = F.arrivals seed n := by
  rw [x]
  rw [conv_congr (y := F.x seed) _ _ _ (by intro i h; simp [h])]
  apply Nat.sub_add_cancel
  change F.arrivals seed n / (F.s+1) ≤ F.arrivals seed n
  have := Nat.mul_div_le (F.arrivals seed n) (F.s+1)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem share (n : Nat) : F.s * F.arrivals seed n ≤ (F.s+1) * F.x seed n := by
  have h : (F.s+1)*F.saved seed n ≤ F.arrivals seed n := Nat.mul_div_le _ _
  rw [← F.split seed n,Nat.add_mul,Nat.one_mul] at h
  rw [← F.split seed n, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

theorem spend_pos {n} (h : 0 < F.arrivals seed n) : 0 < F.x seed n := by
  have g := Nat.lt_of_lt_of_le (Nat.mul_pos F.sp h) (F.share seed n)
  by_cases he : 0 < F.x seed n
  · exact he
  rw [show F.x seed n = 0 by omega, Nat.mul_zero] at g
  omega

theorem shift_pos {n i} (hn : 0 < F.x seed n) (hi : 0 < i)
    (h : i ≤ F.D) (hp : 0 < F.A i) : 0 < F.x seed (n+i) := by
  apply F.spend_pos
  have e := conv_term F.A (F.x seed) (n+i) F.D i hi h (by omega)
  rw [Nat.add_sub_cancel] at e
  have := Nat.mul_pos hp hn
  unfold arrivals
  omega

theorem shifts_pos {n i} (hn : 0 < F.x seed n) (hi : 0 < i)
    (h : i ≤ F.D) (hp : 0 < F.A i) (k) : 0 < F.x seed (n+k*i) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact F.shift_pos seed ih hi h hp

def warm := seed + F.consec * F.consec

theorem eventually_pos : ∀ n ≥ F.warm seed, 0 < F.x seed n := by
  let t := F.consec
  obtain ⟨ht,hd,ha,hb⟩ := F.pair
  change 0 < t at ht
  intro n hn
  change seed+t*t ≤ n at hn
  have hseed : 0 < F.x seed seed := F.spend_pos seed (by simp [arrivals]; omega)
  let q := (n-seed)/t
  let r := (n-seed)%t
  have hq : t ≤ q := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have hr : r < t := Nat.mod_lt _ ht
  have he : n = seed + (q-r)*t + r*(t+1) := by
    have e : q*t+r = n-seed := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_le_mul_right t (show r ≤ q by omega)
    omega
  rw [he]
  exact F.shifts_pos seed (F.shifts_pos seed hseed ht (by omega) ha (q-r)) (by omega) hd hb r


/-- Transfer a lower bound through the finite convolution. -/
theorem convolve_lower (n K M) (hn : F.D ≤ n)
    (prev : ∀ i, n-F.D ≤ i → i < n → M*F.u^i ≤ K*F.v^i*F.x seed i)
    (j : Nat) (hj : j ≤ F.D) :
    M*F.u^n*mass F.A F.u F.v F.D j ≤
      F.u^F.D*K*F.v^n*conv F.A (F.x seed) n j := by
  induction j with
  | zero => simp [mass,conv]
  | succ i ih =>
    rw [mass,conv,if_pos (show i+1 ≤ n by omega),Nat.mul_add, Nat.mul_add (F.u^F.D*K*F.v^n)]
    refine Nat.add_le_add (ih (by omega)) ?_
    have h := prev (n-(i+1)) (by omega) (by omega)
    have hu : F.u^n * F.u^(F.D-(i+1)) = F.u^(n-(i+1))*F.u^F.D := by
      rw [← Nat.pow_add, ← Nat.pow_add, show n + (F.D-(i+1)) = n-(i+1)+F.D by omega]
    have hv : F.v^(n-(i+1)) * F.v^(i+1) = F.v^n := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    calc
      _ = M*(F.u^n*F.u^(F.D-(i+1)))*(F.A (i+1)*F.v^(i+1)) := by ac_rfl
      _ = (F.u^F.D * F.A (i+1) * F.v^(i+1))*(M*F.u^(n-(i+1))) := by rw [hu]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = F.u^F.D*K*(F.v^(n-(i+1))*F.v^(i+1))*(F.A (i+1)*F.x seed (n-(i+1))) := by ac_rfl
      _ = _ := by rw [hv]

def W := (F.s+1)*F.u^F.D

theorem wp : 0 < F.W := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos F.up)

theorem gain : F.W < F.s*F.s := by
  have h : F.u^F.D+1 ≤ F.s := F.rich
  have g : (F.s+1)*(F.u^F.D+1) ≤ (F.s+1)*F.s := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul F.s 1 F.s,Nat.one_mul] at g
  unfold W
  omega

theorem amplify (n K M) (hn : F.D ≤ n) (hm : F.W ≤ M)
    (prev : ∀ i, n-F.D ≤ i → i < n → M*F.u^i ≤ K*F.v^i*F.x seed i) :
    (M+1)*F.u^n ≤ K*F.v^n*F.x seed n := by
  have h : M*F.u^n*F.s ≤ F.u^F.D*K*F.v^n*F.arrivals seed n := by
    refine Nat.le_trans (F.convolve_lower seed n K M hn prev _ (Nat.le_refl _)) ?_
    apply Nat.mul_le_mul_left
    unfold arrivals
    omega
  have h' : (M+1)*F.W ≤ M*(F.s*F.s) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left M (show F.W+1 ≤ F.s*F.s from F.gain))
    rw [Nat.add_mul,Nat.mul_add M F.W,Nat.one_mul,Nat.mul_one]
    omega
  apply Nat.le_of_mul_le_mul_left _ F.wp
  calc
    _ = (M+1)*F.W*F.u^n := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h'
    _ = F.s * (M*F.u^n*F.s) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left F.s h
    _ = F.u^F.D*K*F.v^n*(F.s*F.arrivals seed n) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (F.share seed n)
    _ = _ := by unfold W; ac_rfl

theorem baseline {N : Nat} (hN : ∀ n ≥ N, 0 < F.x seed n) (n) (hn : N ≤ n) :
    F.W*F.u^n ≤ (F.W*F.u^(N+F.D))*F.v^n*F.x seed n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < N+F.D
    · refine Nat.le_trans (Nat.mul_le_mul_left F.W
        (Nat.pow_le_pow_right F.up (Nat.le_of_lt h))) ?_
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos F.pos))
        (Nat.le_mul_of_pos_right _ (hN n hn))
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ F.W)) ?_
      apply F.amplify seed _ _ _ (by omega) (Nat.le_refl _)
      intro i hlo hhi
      exact ih i hhi (by omega)

theorem stage {N : Nat} (hN : ∀ n ≥ N, 0 < F.x seed n)
    (j n) (hn : N + j*F.D ≤ n) :
    (F.W+j)*F.u^n ≤ (F.W*F.u^(N+F.D))*F.v^n*F.x seed n := by
  induction j generalizing n with
  | zero => exact F.baseline seed hN n (by simpa using hn)
  | succ j ih =>
    rw [Nat.succ_mul] at hn
    rw [← Nat.add_assoc]
    apply F.amplify seed _ _ _ (by omega) (by omega)
    intro i hlo hhi
    exact ih i (by omega)

/-- Explicit degree threshold from a single seed. -/
def limitAt (C : Nat) :=
  F.warm seed + (F.W * F.u^(F.warm seed + F.D) * C) * F.D

theorem growth (C : Nat) :
    ∀ n ≥ F.limitAt seed C, C*F.u^n ≤ F.v^n*F.x seed n := by
  let N := F.warm seed
  have hN := F.eventually_pos seed
  let K := F.W * F.u^(N+F.D)
  have hk : 0 < K := Nat.mul_pos F.wp (Nat.pow_pos F.up)
  intro n hn
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ = K*C*F.u^n := by ac_rfl
    _ ≤ (F.W+K*C)*F.u^n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := F.stage seed hN (K*C) n hn
    _ = _ := by unfold K N; ac_rfl


/-- The unused arrivals themselves have the required growth. -/
theorem reserve_growth (C : Nat) :
    ∀ n ≥ F.limitAt seed ((F.s+1)*(C+1)), C*F.u^n ≤ F.v^n*F.saved seed n := by
  have hB := F.growth seed ((F.s+1)*(C+1))
  intro n hn
  have ha : F.x seed n ≤ (F.s+1)*(F.saved seed n + 1) := by
    have e : (F.s+1)*F.saved seed n + F.arrivals seed n % (F.s+1) = F.arrivals seed n :=
      Nat.div_add_mod _ _
    have := F.split seed n
    have := Nat.mod_lt (F.arrivals seed n) (show 0 < F.s + 1 by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have he : (C+1)*F.u^n ≤ F.v^n * (F.saved seed n + 1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < F.s + 1 by omega)
    calc
      _ = (F.s+1)*(C+1)*F.u^n := by ac_rfl
      _ ≤ _ := hB n hn
      _ ≤ _ := Nat.mul_le_mul_left _ ha
      _ = _ := by ac_rfl
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_add, Nat.mul_one] at he
  have := Nat.pow_le_pow_left (Nat.le_of_lt F.rate) n
  omega

/-- A fixed exit of length b from the supplier provides the same growth
in its destination column, with a threshold independent of other exits. -/
theorem exit_growth (C b : Nat) :
    ∀ n ≥ F.limitAt seed (C*F.u^b)+b+1, b < n ∧ C*F.u^n ≤ F.v^n * F.x seed (n-b) := by
  have hB := F.growth seed (C*F.u^b)
  intro n hn
  refine ⟨by omega,?_⟩
  have h := hB (n-b) (by omega)
  rw [Nat.mul_assoc, ← Nat.pow_add, show b+(n-b) = n by omega] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right F.pos (by omega)))

end Family

end SFTDimension.Supply

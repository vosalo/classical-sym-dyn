import SFTDimension.SeriesInverse

/-!
# Uniform division by a Perron zero

Finite polynomial version of the analytic estimate used in relative
comparison.  All polynomial identities are coefficient identities,
and the bound is independent of the degree and order of vanishing.
Coefficients in the lists are in increasing degree.  No numerical
approximation or assumption of convergence is used.
-/
namespace SFTDimension.PerronDivision
open Lean.Grind Semiring Std SeriesInverse IntegralRounding AddCommMonoid AddCommGroup

set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

def eval (r : K) : List K → K
  | [] => 0
  | a::p => a + r * eval r p

def norm (r : K) : List K → K
  | [] => 0
  | a::p => magnitude a + r * norm r p

/-- Coefficients of `(p(t)-p(ρ))/(t-ρ)`, including harmless trailing zeros. -/
def quotient (ρ : K) : List K → List K
  | [] => []
  | _::p => eval ρ p :: quotient ρ p

def coeff : List K → Nat → K
  | [], _ => 0
  | a::_, 0 => a
  | _::p, n+1 => coeff p n

theorem eval_difference (ρ t : K) (p : List K) :
    eval t p - eval ρ p = (t-ρ) * eval t (quotient ρ p) := by
  induction p with
  | nil => simp [eval,quotient]; grind
  | cons a p ih =>
    simp only [eval,quotient]
    grind

/-- This is the actual polynomial identity, not merely equality at
points of an underlying scalar ring. -/
theorem coefficient_difference (ρ : K) (p : List K) (n : Nat) :
    coeff p n = (if n=0 then eval ρ p else coeff (quotient ρ p) (n-1)) -
      ρ * coeff (quotient ρ p) n := by
  induction p generalizing n with
  | nil => simp [coeff,quotient,eval]; grind
  | cons a p ih =>
    cases n with
    | zero => simp [coeff,eval,quotient]; grind
    | succ n =>
      simp only [coeff,quotient,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      cases n with
      | zero => simpa [coeff] using ih 0
      | succ n => simpa [coeff] using ih (n+1)

theorem norm_nonneg {r : K} (hr : 0 ≤ r) (p : List K) : 0 ≤ norm r p := by
  induction p with
  | nil => exact IsPreorder.le_refl _
  | cons a p ih =>
    have h := mag_nonneg a
    have g := OrderedRing.mul_nonneg hr ih
    simp only [norm]
    grind

theorem abs_eval_le (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (p : List K) :
    magnitude (eval ρ p) ≤ norm r p := by
  induction p with
  | nil => simp [eval,norm,magnitude]; grind
  | cons a p ih =>
    simp only [eval,norm]
    have h := mag_add a (ρ * eval ρ p)
    rw [mag_mul] at h
    have g : magnitude ρ = ρ := by simp [magnitude,hρ]
    rw [g] at h
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left ih hρ
    have a2 := OrderedRing.mul_le_mul_of_nonneg_right hr (norm_nonneg (IsPreorder.le_trans _ _ _ hρ hr) p)
    grind

/-- A coupled estimate, stronger than the ordinary division bound:
`(r-ρ)||Q||_r + |p(ρ)| ≤ ||p||_r` for `Q=(p-p(ρ))/(t-ρ)`.
The extra term makes the Horner induction exact. -/
theorem division_bound (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) (p : List K) :
    (r-ρ) * norm r (quotient ρ p) + magnitude (eval ρ p) ≤ norm r p := by
  induction p with
  | nil => simp [eval,norm,quotient,magnitude]; grind
  | cons a p ih =>
    have rp : 0 ≤ r := IsPreorder.le_trans _ _ _ hρ hr
    have z := OrderedRing.mul_le_mul_of_nonneg_left ih rp
    have e := mag_add a (ρ * eval ρ p)
    rw [mag_mul,show magnitude ρ = ρ by simp [magnitude,hρ]] at e
    simp only [eval,quotient,norm]
    grind

/-- Vanishing at the chosen zero permits division without changing the
required initial block of zero coefficients, provided `ρ` is nonzero. -/
theorem quotient_delay (ρ : K) (hρ : 0 < ρ) (p : List K)
    (root : eval ρ p = 0) (n : Nat) (h : ∀ i < n, coeff p i = 0) :
    ∀ i < n, coeff (quotient ρ p) i = 0 := by
  induction p generalizing n with
  | nil => simp [quotient,coeff]
  | cons a p ih =>
    cases n with
    | zero => intro i hi; omega
    | succ n =>
      have az : a = 0 := h 0 (Nat.zero_lt_succ _)
      have rt : ρ * eval ρ p = 0 := by simp only [eval,az] at root; grind
      have e : eval ρ p = 0 := by
        by_cases hn : eval ρ p = 0
        · exact hn
        exfalso
        have hs : eval ρ p < 0 ∨ 0 < eval ρ p := by grind
        rcases hs with hs|hs
        · have g := OrderedRing.mul_pos hρ (show 0 < -eval ρ p by grind)
          rw [Ring.mul_neg,rt] at g
          grind
        · have g := OrderedRing.mul_pos hρ hs
          rw [rt] at g
          grind
      intro i hi
      cases i with
      | zero => exact e
      | succ i => exact ih e n (fun j hj => h (j+1) (by omega)) i (by omega)

/-- When `p(ρ)=0`, division is exact, controlled, and preserves every
specified initial zero coefficient. This is the scalar cancellation
step needed by the finite Perron-shear comparison. -/
theorem divide_root (ρ r : K) (hp : 0 < ρ) (hr : ρ ≤ r) (p : List K)
    (root : eval ρ p = 0) (n : Nat) (h : ∀ i < n, coeff p i = 0) :
    ∃ q : List K,
      (∀ j, coeff p j = (if j=0 then 0 else coeff q (j-1)) - ρ * coeff q j) ∧
      (r-ρ) * norm r q ≤ norm r p ∧ (∀ i < n, coeff q i = 0) := by
  refine ⟨quotient ρ p,?_,?_,quotient_delay ρ hp p root n h⟩
  · intro j
    have e := coefficient_difference ρ p j
    rwa [root] at e
  · have e := division_bound ρ r (by grind) hr p
    rw [root,show magnitude (0:K) = 0 by simp [magnitude]; grind,Semiring.add_zero] at e
    exact e

/-- A delayed polynomial is evaluated at the Perron zero without
paying for high degree.  The scaled form avoids division by a tiny
power of the root. -/
theorem delayed_eval (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r)
    (p : List K) (n : Nat) (h : ∀ i < n, coeff p i = 0) :
    r^n * magnitude (eval ρ p) ≤ ρ^n * norm r p := by
  have rp : 0 ≤ r := IsPreorder.le_trans _ _ _ hρ hr
  induction n generalizing p with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact abs_eval_le ρ r hρ hr p
  | succ n ih =>
    cases p with
    | nil => simp only [eval,norm,show magnitude (0:K) = 0 by simp [magnitude]; grind,Semiring.mul_zero]; exact IsPreorder.le_refl _
    | cons a p =>
      have az : a = 0 := h 0 (Nat.zero_lt_succ _)
      have h' := ih p (fun i hi => h (i+1) (by omega))
      simp only [az,eval,norm,zero_add,mag_mul,show magnitude ρ = ρ by simp [magnitude,hρ],
        show magnitude (0:K) = 0 by simp [magnitude]; grind, pow_succ]
      have f := OrderedRing.mul_le_mul_of_nonneg_left h' (OrderedRing.mul_nonneg rp hρ)
      grind

/-- Coefficient list representing multiplication by `t^n`. -/
def pad : Nat → List K → List K
  | 0,p => p
  | n+1,p => 0 :: pad n p

theorem pad_eval (ρ : K) (n : Nat) (p : List K) : eval ρ (pad n p) = ρ^n * eval ρ p := by
  induction n with
  | zero => simp [pad]; grind
  | succ n ih => simp only [pad,eval,ih,pow_succ]; grind

theorem pad_norm (r : K) (n : Nat) (p : List K) : norm r (pad n p) = r^n * norm r p := by
  induction n with
  | zero => simp [pad]; grind
  | succ n ih =>
    simp only [pad,norm,ih,pow_succ,show magnitude (0:K) = 0 by simp [magnitude]; grind]
    grind

theorem pad_delay (n : Nat) (p : List K) : ∀ i < n, coeff (pad n p) i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

/-- Delayed polynomial with a prescribed value at ρ: if the value is
already of the form `ρ^n a`, the coefficient is `a`, not a quotient
that needs separate error estimates. -/
theorem monomial (ρ r : K) (n : Nat) (a : K) :
    ∃ p : List K, eval ρ p = ρ^n*a ∧ norm r p = r^n*magnitude a ∧
      ∀ i < n, coeff p i = 0 := by
  refine ⟨pad n [a],?_,?_,pad_delay n [a]⟩
  · rw [pad_eval]; simp [eval]; grind
  · rw [pad_norm]; simp [norm]; grind

/-- When the root exists, the controlled quotient also satisfies the
pointwise identity, for all choices of the other argument. -/
theorem divided_eval (ρ t : K) (p : List K) (h : eval ρ p = 0) :
    eval t p = (t-ρ) * eval t (quotient ρ p) := by
  have v := eval_difference ρ t p
  rw [h] at v
  grind

/-- Vanishing of the first n coefficients allows the power t^n to
be removed by `List.drop`, also when the list is shorter than n. -/
theorem eval_drop (ρ : K) (p : List K) (n : Nat)
    (h : ∀ i < n, coeff p i = 0) : eval ρ p = ρ^n * eval ρ (p.drop n) := by
  induction n generalizing p with
  | zero => simp [List.drop]; grind
  | succ n ih =>
    cases p with
    | nil => simp [eval,List.drop]; grind
    | cons a p =>
      have az : a = 0 := h 0 (Nat.zero_lt_succ _)
      have f := ih p (fun i hi => h (i+1) (by omega))
      simp only [az,eval,zero_add,List.drop_succ_cons,pow_succ]
      rw [f]; grind

theorem norm_drop (r : K) (p : List K) (n : Nat)
    (h : ∀ i < n, coeff p i = 0) : norm r p = r^n * norm r (p.drop n) := by
  induction n generalizing p with
  | zero => simp [List.drop]; grind
  | succ n ih =>
    cases p with
    | nil => simp [norm,List.drop]; grind
    | cons a p =>
      have az : a = 0 := h 0 (Nat.zero_lt_succ _)
      have f := ih p (fun i hi => h (i+1) (by omega))
      simp only [az,norm,show magnitude (0:K) = 0 by simp [magnitude]; grind,zero_add,
        List.drop_succ_cons,pow_succ]
      rw [f]; grind

/-- Compress an arbitrary delayed polynomial to a SINGLE monomial
having its value at the Perron zero, without increasing the norm.
No division by ρ^n is needed, even in the construction. -/
theorem compress (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r)
    (p : List K) (n : Nat) (h : ∀ i < n, coeff p i = 0) :
    ∃ a : K, eval ρ (pad n [a]) = eval ρ p ∧ norm r (pad n [a]) ≤ norm r p ∧
      ∀ i < n, coeff (pad n [a]) i = 0 := by
  let a := eval ρ (p.drop n)
  refine ⟨a,?_,?_,pad_delay n [a]⟩
  · rw [pad_eval,eval_drop ρ p n h]
    simp [eval,a]; grind
  · rw [pad_norm,norm_drop r p n h]
    have e := abs_eval_le ρ r hρ hr (p.drop n)
    have f := OrderedRing.mul_le_mul_of_nonneg_left e
      (power_nonneg (IsPreorder.le_trans _ _ _ hρ hr) n)
    simp only [norm,Semiring.mul_zero,Semiring.add_zero,a]
    exact f

theorem sum_scale (d : Nat) (a : K) (f : Fin d → K) :
    sum d (fun i => a * f i) = a * sum d f := by
  induction d with
  | zero => simp [sum]; grind
  | succ d ih => simp only [sum,ih]; grind

/-- Compress a linear combination of delayed polynomials to a single
monomial, with the weighted triangle bound. The weights can be the
entries obtained from solving the Perron minor. -/
theorem compress_linear (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) {d : Nat}
    (c : Fin d → K) (p : Fin d → List K) (n : Nat)
    (h : ∀ j i, i < n → coeff (p j) i = 0) :
    ∃ a : K,
      eval ρ (pad n [a]) = sum d (fun i => c i * eval ρ (p i)) ∧
      norm r (pad n [a]) ≤ sum d (fun i => magnitude (c i) * norm r (p i)) := by
  let a := sum d (fun i => c i * eval ρ ((p i).drop n))
  refine ⟨a,?_,?_⟩
  · rw [pad_eval]
    have e : eval ρ [a] = a := by simp [eval]; grind
    rw [e]
    simp only [a,←sum_scale]
    apply congrArg (sum d)
    funext j
    rw [eval_drop ρ (p j) n (h j)]
    grind
  · rw [pad_norm]
    have e : norm r [a] = magnitude a := by simp [norm]; grind
    rw [e]
    have rp : 0 ≤ r := IsPreorder.le_trans _ _ _ hρ hr
    have g := power_nonneg rp n
    have t := OrderedRing.mul_le_mul_of_nonneg_left
      (mag_sum (fun i => c i * eval ρ ((p i).drop n))) g
    have b : r^n * sum d (fun i => magnitude (c i * eval ρ ((p i).drop n))) ≤
        sum d (fun i => magnitude (c i) * norm r (p i)) := by
      rw [←sum_scale]
      apply sum_mono
      intro i
      rw [mag_mul, norm_drop r (p i) n (h i)]
      have f := abs_eval_le ρ r hρ hr ((p i).drop n)
      have l := OrderedRing.mul_le_mul_of_nonneg_left f (OrderedRing.mul_nonneg g (mag_nonneg (c i)))
      grind
    exact IsPreorder.le_trans _ _ _ t b

/-- Action on rows of the rank-one shear I+e_o z. -/
def shearRow {d : Nat} (o : Fin d) (z v : Fin d → K) : Fin d → K :=
  fun j => v j + v o * z j

/-- Explicit determinant-one shear inverse, expressed on rows. -/
theorem shear_inverse {d : Nat} (o : Fin d) (z v : Fin d → K) (h : z o = 0) :
    shearRow o (fun j => -z j) (shearRow o z v) = v := by
  funext j
  simp only [shearRow,h]
  grind

/-- A controlled delayed row correction.  The desired change of a
normalized null row is given as linear combinations of evaluated
entry errors. The result uses one monomial per entry of the shear,
and the bound is independent of the order of agreement. -/
theorem align_row (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) {d e : Nat}
    (o : Fin d) (w v : Fin d → K) (wn : w o = 1) (vn : v o = 1)
    (c : Fin d → Fin e → K) (p : Fin d → Fin e → List K) (n : Nat)
    (h : ∀ j l i, i < n → coeff (p j l) i = 0)
    (eq : ∀ j, v j - w j = sum e (fun l => c j l * eval ρ (p j l))) :
    ∃ q : Fin d → List K,
      q o = [] ∧ (∀ j, ∃ a : K, q j = [] ∨ q j = pad n [a]) ∧
      (∀ j i, i < n → coeff (q j) i = 0) ∧
      shearRow o (fun j => eval ρ (q j)) w = v ∧
      (∀ j, norm r (q j) ≤ sum e (fun l => magnitude (c j l) * norm r (p j l))) ∧
      (∀ t u, shearRow o (fun j => -eval t (q j)) (shearRow o (fun j => eval t (q j)) u) = u) := by
  classical
  have rp : 0 ≤ r := IsPreorder.le_trans _ _ _ hρ hr
  have f : ∀ j : Fin d, ∃ a : K,
      eval ρ (pad n [a]) = v j - w j ∧
      norm r (pad n [a]) ≤ sum e (fun l => magnitude (c j l) * norm r (p j l)) := by
    intro j
    obtain ⟨a,g,b⟩ := compress_linear ρ r hρ hr (c j) (p j) n (h j)
    exact ⟨a,g.trans (eq j).symm,b⟩
  let a := fun j => Classical.choose (f j)
  let q := fun j => if j=o then [] else pad n [a j]
  refine ⟨q,by simp [q],?_,?_,?_,?_,?_⟩
  · intro j
    exact ⟨a j,by unfold q; split <;> simp⟩
  · intro j i hi
    unfold q; split
    · rfl
    · exact pad_delay n [a j] i hi
  · funext j
    by_cases hj : j=o
    · subst j; simp [q,shearRow,wn,vn,eval]; grind
    · simp only [shearRow,wn,q,if_neg hj,one_mul]
      have z := (Classical.choose_spec (f j)).1
      change eval ρ (pad n [a j]) = v j - w j at z
      grind
  · intro j
    unfold q; split
    · change 0 ≤ sum e (fun l => magnitude (c j l) * norm r (p j l))
      have g := sum_mono (f:=fun _ : Fin e => (0:K))
        (g:=fun l => magnitude (c j l) * norm r (p j l))
        (fun l => OrderedRing.mul_nonneg (mag_nonneg _) (norm_nonneg rp _))
      rw [sum_zero _ (fun _ => rfl)] at g
      exact g
    · exact (Classical.choose_spec (f j)).2
  · intro t u
    apply shear_inverse
    simp [q,eval]

/-- The Horner norm bounds every finite coefficient SeriesInverse.mass. -/
theorem mass_coeff (r : K) (hr : 0 ≤ r) (p : List K) (n : Nat) :
    SeriesInverse.mass r (coeff p) n ≤ norm r p := by
  induction n generalizing p with
  | zero => rw [SeriesInverse.mass,initial]; exact norm_nonneg hr p
  | succ n ih =>
    cases p with
    | nil =>
      have z : SeriesInverse.mass r (coeff ([] : List K)) (n+1) = 0 := by
        unfold SeriesInverse.mass total
        apply sum_zero
        intro i
        simp [coeff,weight,magnitude]; grind
      rw [z,norm]; exact IsPreorder.le_refl _
    | cons a p =>
      unfold SeriesInverse.mass
      rw [first]
      have h : total n (fun i => weight r (coeff (a::p)) (i+1)) = r * SeriesInverse.mass r (coeff p) n := by
        unfold SeriesInverse.mass total
        rw [←sum_scale]
        apply congrArg (sum n)
        funext i
        simp only [weight,coeff,pow_succ]
        grind
      rw [h,weight,coeff,pow_zero,mul_one,norm]
      have g := OrderedRing.mul_le_mul_of_nonneg_left (ih p) hr
      grind

/-- Multiplication of coefficient streams by the linear polynomial
`t-ρ`. -/
def linear (ρ : K) (x : Nat → K) (i : Nat) := (if i=0 then 0 else x (i-1)) - ρ*x i

/-- Cancellation before or after multiplication by any formal series
is the same, as an identity of all coefficients. -/
theorem linear_mul (ρ : K) (x y : Nat → K) :
    linear ρ (SeriesInverse.mul x y) = SeriesInverse.mul (linear ρ x) y := by
  funext k
  cases k with
  | zero =>
    simp only [linear,SeriesInverse.mul,last,initial,Nat.sub_zero]
    grind
  | succ k =>
    simp only [linear,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,SeriesInverse.mul]
    have e : total (k+1+1) (fun i =>
          ((if k+1-i=0 then 0 else x (k+1-i-1)) - ρ*x (k+1-i))*y i) =
        total (k+1) (fun i => x (k-i)*y i) - ρ*total (k+1+1) (fun i => x (k+1-i)*y i) := by
      rw [last (k+1) (fun i =>
          ((if k+1-i=0 then 0 else x (k+1-i-1)) - ρ*x (k+1-i))*y i),
          last (k+1) (fun i => x (k+1-i)*y i)]
      have h : total (k+1) (fun i =>
          ((if k+1-i=0 then 0 else x (k+1-i-1)) - ρ*x (k+1-i))*y i) =
          total (k+1) (fun i => x (k-i)*y i) - ρ*total (k+1) (fun i => x (k+1-i)*y i) := by
        have z : total (k+1) (fun i =>
          ((if k+1-i=0 then 0 else x (k+1-i-1)) - ρ*x (k+1-i))*y i) =
          total (k+1) (fun i => x (k-i)*y i + (-(ρ*(x (k+1-i)*y i)))) := by
          apply total_congr
          intro i hi
          rw [if_neg (by omega : k+1-i ≠ 0),show k+1-i-1=k-i by omega]
          grind
        rw [z,total_add]
        have sc : total (k+1) (fun i => -(ρ*(x (k+1-i)*y i))) =
             (-ρ)*total (k+1) (fun i => x (k+1-i)*y i) := by
          unfold total
          rw [←sum_scale]
          apply congrArg (sum (k+1))
          funext i; grind
        rw [sc]; grind
      rw [h,Nat.sub_self,if_pos rfl]
      grind
    exact e.symm

/-- Final scalar analytic input for the Perron correction: if the
remaining determinant factor already has a bounded reciprocal `g`,
cancel the linear zero and multiply by `g`. The bound and delay hold
on every finite cutoff of the resulting formal power series. -/
theorem quotient_series (ρ r : K) (hp : 0 < ρ) (hr : ρ ≤ r)
    (p : List K) (root : eval ρ p = 0) (n : Nat) (hn : 0 < n)
    (h : ∀ i < n, coeff p i = 0) (g : Nat → K) (B : K)
    (bound : ∀ k, SeriesInverse.mass r g k ≤ B) :
    ∃ z : Nat → K,
      linear ρ z = SeriesInverse.mul (coeff p) g ∧ Delay n z ∧
      (∀ k, (r-ρ)*SeriesInverse.mass r z k ≤ norm r p * B) := by
  obtain ⟨q,eq,bd,late⟩ := divide_root ρ r hp hr p root n h
  have rp : 0 ≤ r := by grind
  have zρ : 0 ≤ r-ρ := by grind
  have bpos : 0 ≤ B := by
    have e := bound 0
    rw [SeriesInverse.mass,initial] at e
    exact e
  refine ⟨SeriesInverse.mul (coeff q) g,?_,?_,?_⟩
  · rw [linear_mul]
    have e : linear ρ (coeff q) = coeff p := funext (fun k => (eq k).symm)
    rw [e]
  · intro j hj
    unfold SeriesInverse.mul total
    apply sum_zero
    intro i
    change coeff q (j-i.val) * g i.val = 0
    rw [late (j-i.val) (by omega),zero_mul]
  · intro k
    have f := mass_product rp (late 0 hn) g k
    have e := OrderedRing.mul_le_mul_of_nonneg_right (mass_coeff r rp q k) (mass_nonneg rp g k)
    have f' := OrderedRing.mul_le_mul_of_nonneg_left (bound k) (norm_nonneg rp q)
    have t := OrderedRing.mul_le_mul_of_nonneg_left
      (IsPreorder.le_trans _ _ _ f (IsPreorder.le_trans _ _ _ e f')) zρ
    have t' := OrderedRing.mul_le_mul_of_nonneg_right bd bpos
    grind

/-- Finite row multiplication and matrix product at the evaluation
point. These definitions use the same finite sum as the series API. -/
def rowMul {d e : Nat} (v : Fin d → K) (A : Fin d → Fin e → K) : Fin e → K :=
  fun j => sum d (fun i => v i * A i j)
def matMul {d e f : Nat} (A : Fin d → Fin e → K) (B : Fin e → Fin f → K) : Fin d → Fin f → K :=
  fun i => rowMul (A i) B

theorem sum_swap (d e : Nat) (f : Fin d → Fin e → K) :
    sum d (fun i => sum e (f i)) = sum e (fun j => sum d (fun i => f i j)) := by
  induction d with
  | zero =>
    change 0 = sum e (fun _ => 0)
    rw [sum_zero _ (fun _ => rfl)]
  | succ d ih =>
    rw [sum,ih]
    simp only [sum,←sum_add]

theorem row_assoc {d e f : Nat} (v : Fin d → K) (A : Fin d → Fin e → K)
    (B : Fin e → Fin f → K) : rowMul (rowMul v A) B = rowMul v (matMul A B) := by
  funext j
  change sum e (fun k => sum d (fun i => v i * A i k) * B k j) =
    sum d (fun i => v i * sum e (fun k => A i k * B k j))
  have h : sum e (fun k => sum d (fun i => v i * A i k) * B k j) =
      sum e (fun k => sum d (fun i => v i * (A i k * B k j))) := by
    apply congrArg (sum e)
    funext k
    rw [CommSemiring.mul_comm _ (B k j),←sum_scale]
    apply congrArg (sum d)
    funext i; grind
  rw [h,sum_swap]
  apply congrArg (sum d)
  funext i
  exact sum_scale e (v i) (fun k => A i k * B k j)

theorem row_sub {d e : Nat} (u v : Fin d → K) (A : Fin d → Fin e → K) :
    rowMul (fun i => u i-v i) A = fun j => rowMul u A j-rowMul v A j := by
  funext j
  unfold rowMul
  have t : sum d (fun i => (u i-v i)*A i j) = sum d (fun i => u i*A i j + (- (v i*A i j))) := by
    apply congrArg (sum d); funext i; grind
  rw [t,sum_add]
  have h : sum d (fun i => -(v i*A i j)) = (-1)*sum d (fun i => v i*A i j) := by
    rw [←sum_scale]; apply congrArg (sum d); funext i; grind
  rw [h]; grind

theorem row_addMat {d e : Nat} (w : Fin d → K) (A B : Fin d → Fin e → K) :
    rowMul w (fun i j => A i j + B i j) = fun j => rowMul w A j + rowMul w B j := by
  funext j
  unfold rowMul
  have t : sum d (fun i => w i*(A i j+B i j)) = sum d (fun i => w i*A i j + w i*B i j) := by
    apply congrArg (sum d); funext i; grind
  rw [t,sum_add]

theorem row_neg {d e : Nat} (v : Fin d → K) (A : Fin d → Fin e → K) :
    rowMul (fun i => -v i) A = fun j => -rowMul v A j := by
  funext j
  unfold rowMul
  have h : sum d (fun i => -v i*A i j) = (-1)*sum d (fun i => v i*A i j) := by
    rw [←sum_scale]; apply congrArg (sum d); funext i; grind
  rw [h]; grind

/-- An inverse of the minor omitting o, padded by zeros, need only be
an inverse on rows other than o. No condition on the omitted row. -/
theorem minor_inverse_effect {d : Nat} (o : Fin d) (u : Fin d → K)
    (A J : Fin d → Fin d → K) (hz : u o = 0)
    (inv : ∀ i j, i ≠ o → matMul A J i j = if i=j then 1 else 0) :
    rowMul (rowMul u A) J = u := by
  rw [row_assoc]
  funext j
  unfold rowMul
  have e : sum d (fun i => u i * matMul A J i j) = sum d (fun i => if i=j then u j else 0) := by
    apply congrArg (sum d)
    funext i
    by_cases h : i=o
    · subst i
      rw [hz,zero_mul]
      split
      next h => subst j; exact hz.symm
      next _ => rfl
    · rw [inv i j h]
      by_cases q : i=j
      · subst i; simp only [if_true,mul_one]
      · simp only [if_neg q,Semiring.mul_zero]
  rw [e,sum_pick]

/-- The actual matrix input for the left correction: evaluated matrices
F, X differ by delayed polynomial entries; w and v are normalized
left null rows. J is the inverse of the ordinary minor of X, extended
by zero in the omitted row and column. The conclusion constructs the
rank-one left shear with explicit bounds on all its entries. -/
theorem align_minor (ρ r : K) (hρ : 0 ≤ ρ) (hr : ρ ≤ r) {d : Nat}
    (o : Fin d) (w v : Fin d → K) (wn : w o = 1) (vn : v o = 1)
    (F X J : Fin d → Fin d → K) (err : Fin d → Fin d → List K) (n : Nat)
    (delay : ∀ i j k, k < n → coeff (err i j) k = 0)
    (ex : ∀ i j, X i j = F i j + eval ρ (err i j))
    (wf : rowMul w F = fun _ => 0) (vx : rowMul v X = fun _ => 0)
    (inv : ∀ i j, i ≠ o → matMul X J i j = if i=j then 1 else 0) :
    ∃ q : Fin d → List K,
      q o = [] ∧ (∀ j, ∃ a : K, q j = [] ∨ q j = pad n [a]) ∧
      (∀ j k, k < n → coeff (q j) k = 0) ∧
      shearRow o (fun j => eval ρ (q j)) w = v ∧
      (∀ j, norm r (q j) ≤ sum d (fun k => magnitude (J k j) *
        sum d (fun i => magnitude (w i) * norm r (err i k)))) ∧
      (∀ t u, shearRow o (fun j => -eval t (q j)) (shearRow o (fun j => eval t (q j)) u) = u) := by
  classical
  let E := fun i j => eval ρ (err i j)
  have xeq : X = fun i j => F i j+E i j := funext (fun i => funext (ex i))
  have z : (fun i => v i-w i) o = 0 := by simp [wn,vn]; grind
  have a : rowMul (fun i => v i-w i) X = rowMul (fun i => -w i) E := by
    rw [row_sub,row_neg,vx]
    have r : rowMul w X = rowMul w E := by
      rw [xeq,row_addMat,wf]
      funext j; grind
    rw [r]; funext j; grind
  have vdiff := minor_inverse_effect o (fun i => v i-w i) X J z inv
  rw [a] at vdiff
  have g : ∀ k : Fin d, ∃ b : K,
      eval ρ (pad n [b]) = rowMul (fun i => -w i) E k ∧
      norm r (pad n [b]) ≤ sum d (fun i => magnitude (w i)*norm r (err i k)) := by
    intro k
    obtain ⟨b,e,f⟩ := compress_linear ρ r hρ hr (fun i => -w i) (fun i => err i k) n
      (fun i l hl => delay i k l hl)
    simp only [mag_neg] at f
    exact ⟨b,e,f⟩
  let p := fun k => pad n [Classical.choose (g k)]
  have eq : ∀ j, v j-w j = sum d (fun k => J k j * eval ρ (p k)) := by
    intro j
    rw [←show rowMul (rowMul (fun i => -w i) E) J j = v j-w j from congrFun vdiff j]
    apply congrArg (sum d)
    funext k
    have e := (Classical.choose_spec (g k)).1
    change eval ρ (p k) = _ at e
    rw [e]; grind
  obtain ⟨q,qo,mon,dl,align,bd,iv⟩ := align_row ρ r hρ hr o w v wn vn (fun j k => J k j)
      (fun _ k => p k) n (fun j k i hi => pad_delay n [Classical.choose (g k)] i hi) eq
  refine ⟨q,qo,mon,dl,align,?_,iv⟩
  intro j
  apply IsPreorder.le_trans _ _ _ (bd j)
  apply sum_mono
  intro k
  exact OrderedRing.mul_le_mul_of_nonneg_left (Classical.choose_spec (g k)).2 (mag_nonneg _)

theorem row_scale {d e : Nat} (c : K) (v : Fin d → K) (A : Fin d → Fin e → K) :
    rowMul (fun i => c*v i) A = fun j => c*rowMul v A j := by
  funext j
  unfold rowMul
  rw [←sum_scale]
  apply congrArg (sum d); funext i; grind

theorem shear_scale {d : Nat} (o : Fin d) (c : K) (z v : Fin d → K) :
    shearRow o z (fun i => c*v i) = fun j => c*shearRow o z v j := by
  funext j; unfold shearRow; grind

/-- At the zero, all rows of the adjugate lie in the same one-
dimensional left nullspace. After the normalized shear they are all
in the left nullspace of X. Thus the numerator of E-I vanishes. -/
theorem cancel_numerator {d : Nat} (o : Fin d) (F X A : Fin d → Fin d → K)
    (w v z : Fin d → K) (wf : rowMul w F = fun _ => 0) (vx : rowMul v X = fun _ => 0)
    (align : shearRow o z w = v)
    (rows : ∀ i, ∃ c : K, A i = fun j => c*w j) :
    ∀ i j, rowMul (shearRow o z (A i)) X j - rowMul (A i) F j = 0 := by
  intro i j
  obtain ⟨c,e⟩ := rows i
  rw [e,shear_scale,align,row_scale,row_scale,vx,wf]
  grind

/-- Entrywise right correction for the exact polynomial numerator.
The input `g` is the reciprocal of the determinant with the simple
Perron factor removed. All bounds are partial coefficient sums; the
root cancellation, delay and coefficient identities have no analytic
hypotheses beyond those displayed. -/
theorem right_correction (ρ r : K) (hp : 0 < ρ) (hr : ρ ≤ r) {d : Nat}
    (o : Fin d) (F X A : Fin d → Fin d → K) (w v z : Fin d → K)
    (wf : rowMul w F = fun _ => 0) (vx : rowMul v X = fun _ => 0)
    (align : shearRow o z w = v) (rows : ∀ i, ∃ c : K, A i = fun j => c*w j)
    (P : Fin d → Fin d → List K) (n : Nat) (hn : 0 < n)
    (value : ∀ i j, eval ρ (P i j) = rowMul (shearRow o z (A i)) X j - rowMul (A i) F j)
    (late : ∀ i j l, l < n → coeff (P i j) l = 0)
    (g : Nat → K) (B : K) (bound : ∀ k, SeriesInverse.mass r g k ≤ B) :
    ∃ Z : Fin d → Fin d → Nat → K,
      (∀ i j, linear ρ (Z i j) = SeriesInverse.mul (coeff (P i j)) g) ∧
      (∀ i j, Delay n (Z i j)) ∧
      ∀ i j k, (r-ρ)*SeriesInverse.mass r (Z i j) k ≤ norm r (P i j)*B := by
  classical
  have root : ∀ i j, eval ρ (P i j) = 0 := fun i j =>
    (value i j).trans (cancel_numerator o F X A w v z wf vx align rows i j)
  have t := fun i j => quotient_series ρ r hp hr (P i j) (root i j) n hn (late i j) g B bound
  let Z := fun i j => Classical.choose (t i j)
  exact ⟨Z, fun i j => (Classical.choose_spec (t i j)).1,
    fun i j => (Classical.choose_spec (t i j)).2.1,fun i j => (Classical.choose_spec (t i j)).2.2⟩

end SFTDimension.PerronDivision

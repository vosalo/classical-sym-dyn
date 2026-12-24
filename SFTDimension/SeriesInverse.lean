import SFTDimension.IntegralRounding

/-!
Scalar inverse for the determinant correction in §5.2.

The kth coefficient is computed directly from the first k coefficients
of the inverse error. The norm estimates hold at each cutoff, without
a completeness or convergence hypothesis. The same coefficient routine
works on the integer input and in the larger coefficient ring.
-/
namespace SFTDimension.SeriesInverse
open Lean.Grind Semiring Std
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Ring K] {a n : Nat}

/-- Finite sum on the initial interval [0,n). -/
def total (n : Nat) (f : Nat → K) := sum n (fun i => f i.val)

theorem initial (f : Nat → K) : total 0 f = 0 := rfl
theorem last (n : Nat) (f : Nat → K) : total (n+1) f = total n f + f n := by
  rw [total,sum]
  rfl

theorem first (n : Nat) (f : Nat → K) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => rw [last,initial,initial,add_comm]
  | succ n ih => rw [last,ih,last,add_assoc]

theorem total_add (n : Nat) (f g : Nat → K) :
    total n (fun i => f i + g i) = total n f + total n g :=
  sum_add _ _

theorem total_mul (n : Nat) (f : Nat → K) (z : K) :
    total n (fun i => f i * z) = total n f * z := by
  induction n with
  | zero => rw [initial,initial,zero_mul]
  | succ n ih => rw [last,last,ih,right_distrib]

theorem total_congr (f g : Nat → K) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  congrArg (sum n) (funext fun i => h i.val i.isLt)

theorem reverse (n : Nat) (f : Nat → K) :
    total (n+1) (fun i => f (n-i)) = total (n+1) f := by
  induction n with
  | zero => rw [last,last,initial,initial]
  | succ n ih =>
    rw [first,last (n+1) f]
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,ih,add_comm]

def unit (K : Type) [Ring K] : Nat → K := fun n => if n = 0 then 1 else 0
def plus (x : Nat → K) (n : Nat) := unit K n + x n

/-- Scalar Cauchy product with both endpoints. -/
def mul (x y : Nat → K) (n : Nat) := total (n+1) (fun i => x (n-i) * y i)

/-- The term containing the current coefficient of y is omitted. -/
def lower (x y : Nat → K) (n : Nat) := total n (fun i => x (n-i)*y i)

def Delay (a : Nat) (x : Nat → K) := ∀ n, n < a → x n = 0
def Integral (x : Nat → K) := ∀ n, ∃ z : Int, x n = ↑z

theorem unit_mul (x : Nat → K) : mul (unit K) x = x := by
  funext n
  unfold mul total
  have eq : (fun i : Fin (n+1) => unit K (n-i.val) * x i.val) =
      fun i => if i = Fin.last n then x n else 0 := by
    funext i
    by_cases h : i.val=n
    · rw [if_pos (show i = Fin.last n from Fin.ext h),h,Nat.sub_self,unit,if_pos rfl,one_mul]
    rw [unit,if_neg (show n-i.val ≠ 0 by omega),zero_mul,
      if_neg (show i ≠ Fin.last n from fun e => h (congrArg Fin.val e))]
  rw [eq,sum_pick]

theorem mul_unit (x : Nat → K) : mul x (unit K) = x := by
  funext n
  unfold mul total
  have eq : (fun i : Fin (n+1) => x (n-i.val)*unit K i.val) =
      fun i => if i = 0 then x n else 0 := by
    funext i
    by_cases h : i.val=0
    · rw [if_pos (show i = 0 from Fin.ext h),h,Nat.sub_zero,unit,if_pos rfl,mul_one]
    rw [unit,if_neg h,mul_zero,
      if_neg (show i ≠ 0 from fun e => h (congrArg Fin.val e))]
  rw [eq,sum_pick]

theorem expand (x y : Nat → K) (n : Nat) :
    mul (plus x) (plus y) n = unit K n + y n + (x n + mul x y n) := by
  have l : mul (plus x) (plus y) n = mul (unit K) (plus y) n + mul x (plus y) n := by
    unfold mul plus
    simp only [right_distrib]
    exact total_add _ _ _
  have r : mul x (plus y) n = mul x (unit K) n + mul x y n := by
    unfold mul plus
    simp only [left_distrib]
    exact total_add _ _ _
  rw [l,r,unit_mul,mul_unit]
  rfl

theorem lower_eq (x y : Nat → K) (hx : x 0 = 0) : mul x y = lower x y := by
  funext n
  rw [mul,last,Nat.sub_self,hx,zero_mul,add_zero]
  rfl

/-- The nonconstant part of the reciprocal. -/
def err (x : Nat → K) (n : Nat) : K :=
  -(x n + sum n (fun i => x (n-i.val)*err x i.val))
termination_by n
decreasing_by exact i.isLt

theorem recursion (x : Nat → K) (n : Nat) :
    err x n = -(x n + lower x (err x) n) := by
  rw [err.eq_def x n]
  rfl

theorem delay {x : Nat → K} (h : Delay a x) : Delay a (err x) := by
  intro n hn
  rw [recursion,h _ hn]
  have z : lower x (err x) n = 0 := by
    apply sum_zero
    intro i
    dsimp only
    rw [h _ (by omega),zero_mul]
  rw [z]
  grind

theorem inverse {x : Nat → K} (h : x 0 = 0) : mul (plus x) (plus (err x)) = unit K := by
  funext n
  rw [expand,lower_eq x _ h,recursion]
  grind

theorem sum_integral {f : Fin n → K} (h : ∀ i, ∃ z : Int, f i = ↑z) :
    ∃ z : Int, sum n f = ↑z := by
  induction n with
  | zero => exact ⟨0,Ring.intCast_zero.symm⟩
  | succ n ih =>
    obtain ⟨a,t⟩ := ih (f:=fun i => f i.castSucc) (fun i => h _)
    obtain ⟨b,v⟩ := h (Fin.last n)
    exact ⟨a+b,by rw [sum,t,v,Ring.intCast_add]⟩

theorem integral {x : Nat → K} (h : Integral x) : Integral (err x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,hm⟩ := h n
    have t : ∃ z : Int, lower x (err x) n = ↑z := by
      apply sum_integral
      intro i
      obtain ⟨a,u⟩ := h (n-i.val)
      obtain ⟨b,v⟩ := ih i.val i.isLt
      exact ⟨a*b,by dsimp only; rw [u,v,Ring.intCast_mul]⟩
    obtain ⟨z,e⟩ := t
    exact ⟨-(m+z),by rw [recursion,hm,e,Ring.intCast_neg,Ring.intCast_add]⟩

theorem integral_plus {x : Nat → K} (h : Integral x) : Integral (plus x) := by
  intro n
  obtain ⟨z,e⟩ := h n
  rw [plus,e,unit]
  split
  · exact ⟨1+z,by rw [Ring.intCast_add,Ring.intCast_one]⟩
  · exact ⟨z,by rw [add_comm,add_zero]⟩


section Commutative
variable {L : Type} [CommRing L]

theorem comm (x y : Nat → L) : mul x y = mul y x := by
  funext n
  unfold mul
  rw [←reverse n (fun i => y (n-i)*x i)]
  apply total_congr
  intro i hi
  rw [show n-(n-i)=i by omega,CommSemiring.mul_comm]

theorem inverse_left {x : Nat → L} (h : x 0 = 0) :
    mul (plus (err x)) (plus x) = unit L := by
  rw [comm,inverse h]

end Commutative

section Order
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

omit [LawfulOrderLT K] in
theorem sum_mono {f g : Fin n → K} (h : ∀ i, f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => rw [sum,sum]; exact IsPreorder.le_refl _
  | succ n ih =>
    rw [sum,sum]
    exact OrderedAdd.add_le_add (ih (fun i => h i.castSucc)) (h _)

omit [LawfulOrderLT K] in
theorem monotone {f g : Nat → K} (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g :=
  sum_mono fun i => h i.val i.isLt

theorem positive {f : Nat → K} (h : ∀ i, 0 ≤ f i) (n) : 0 ≤ total n f := by
  induction n with
  | zero => rw [initial]; exact IsPreorder.le_refl _
  | succ n ih =>
    rw [last]
    have := h n
    grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem triangle_step (x y : Nat → K) (n : Nat) :
    total (n+1) (lower x y) = total n (fun i => x (i+1))*y 0 +
      total n (lower x (fun i => y (i+1))) := by
  have t : lower x y 0 = 0 := rfl
  have e (k) : lower x y (k+1) = x (k+1) * y 0 + lower x (fun i => y (i+1)) k := by
    rw [lower,first,lower]
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
  rw [first,t,add_comm,add_zero]
  simp only [e]
  rw [total_add,total_mul]

/-- The strict convolution triangle fits in a rectangle with a shorter
second side. No rearrangement of infinite series is involved. -/
theorem triangle {x y : Nat → K} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (n : Nat) :
    total (n+1) (lower x y) ≤ total (n+1) x * total n y := by
  induction n generalizing y with
  | zero =>
    rw [triangle_step,initial,initial,initial,zero_mul,mul_zero,add_zero]
    exact IsPreorder.le_refl _
  | succ n ih =>
    have step : total (n+1) x ≤ total (n+1+1) x := by
      rw [last (n+1)]
      have := hx (n+1)
      grind
    have head : total (n+1) (fun i => x (i+1)) ≤ total (n+1+1) x := by
      rw [first (n+1)]
      have := hx 0
      grind
    have h := ih (y:=fun i => y (i+1)) (fun i => hy _)
    have t := OrderedRing.mul_le_mul_of_nonneg_right step
      (positive (f:=fun i => y (i+1)) (fun i => hy _) n)
    have v := OrderedRing.mul_le_mul_of_nonneg_right head (hy 0)
    rw [triangle_step,first n y,left_distrib]
    exact OrderedAdd.add_le_add v (IsPreorder.le_trans _ _ _ h t)

variable [DecidableLE K]

theorem mag_nonneg (x : K) : 0 ≤ magnitude x := by
  unfold magnitude
  split <;> grind

theorem mag_neg (x : K) : magnitude (-x) = magnitude x := by
  unfold magnitude
  split <;> split <;> grind

theorem mag_add (x y : K) : magnitude (x+y) ≤ magnitude x + magnitude y := by
  unfold magnitude
  split <;> split <;> split <;> grind

theorem mag_mul (x y : K) : magnitude (x*y) = magnitude x * magnitude y := by
  have pos := OrderedRing.mul_nonneg (mag_nonneg x) (mag_nonneg y)
  unfold magnitude at *
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [hx,hy,if_true,if_false,Ring.mul_neg,Ring.neg_mul] at * <;> split <;> grind

theorem mag_sum (f : Fin n → K) : magnitude (sum n f) ≤ sum n (fun i => magnitude (f i)) := by
  induction n with
  | zero =>
    rw [sum,sum,magnitude]
    split <;> grind
  | succ n ih =>
    rw [sum,sum]
    exact IsPreorder.le_trans _ _ _ (mag_add _ _) (OrderedAdd.add_le_add
      (ih fun i => f i.castSucc) (IsPreorder.le_refl _))

end Order


section Estimates
variable {L : Type} [CommRing L] [LE L] [LT L] [IsLinearOrder L]
  [LawfulOrderLT L] [OrderedRing L] [DecidableLE L] {r : L}

def weight (r : L) (x : Nat → L) (k : Nat) := magnitude (x k)*r^k
def mass (r : L) (x : Nat → L) (n : Nat) := total n (weight r x)

theorem weight_nonneg (hr : 0 ≤ r) (x : Nat → L) (i : Nat) : 0 ≤ weight r x i :=
  OrderedRing.mul_nonneg (mag_nonneg _) (power_nonneg hr i)

theorem mass_nonneg (hr : 0 ≤ r) (x : Nat → L) (n : Nat) : 0 ≤ mass r x n :=
  positive (weight_nonneg hr x) n

theorem weighted (hr : 0 ≤ r) (x y : Nat → L) (n : Nat) :
    weight r (lower x y) n ≤ lower (weight r x) (weight r y) n := by
  let f := fun i => x (n-i)*y i
  have h : magnitude (total n f) ≤ total n (fun i => magnitude (f i)) :=
    mag_sum (fun i : Fin n => f i.val)
  have z := OrderedRing.mul_le_mul_of_nonneg_right h (power_nonneg hr n)
  rw [←total_mul] at z
  have eq : total n (fun i => magnitude (f i)*r^n) =
      lower (weight r x) (weight r y) n := by
    apply total_congr
    intro i hi
    have split : r^n = r^(n-i)*r^i := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    unfold f weight
    rw [mag_mul,split]
    grind
  rw [eq] at z
  exact z

theorem estimate_step (hr : 0 ≤ r) (x : Nat → L) (n : Nat) :
    weight r (err x) n ≤ weight r x n + lower (weight r x) (weight r (err x)) n := by
  have t := OrderedRing.mul_le_mul_of_nonneg_right (mag_add (x n) (lower x (err x) n))
    (power_nonneg hr n)
  rw [right_distrib] at t
  change magnitude (err x n)*r^n ≤ _
  rw [recursion,mag_neg]
  exact IsPreorder.le_trans _ _ _ t (OrderedAdd.add_le_add (IsPreorder.le_refl _)
    (weighted hr x (err x) n))

theorem estimate_next (hr : 0 ≤ r) (x : Nat → L) (n : Nat) :
    mass r (err x) (n+1) ≤ mass r x (n+1) + mass r x (n+1)*mass r (err x) n := by
  have t : mass r (err x) (n+1) ≤ total (n+1) (fun i =>
      weight r x i + lower (weight r x) (weight r (err x)) i) :=
    monotone (fun i _ => estimate_step hr x i)
  rw [total_add] at t
  exact IsPreorder.le_trans _ _ _ t (OrderedAdd.add_le_add (IsPreorder.le_refl _)
    (triangle (weight_nonneg hr x) (weight_nonneg hr (err x)) n))

/-- The geometric estimate at a single cutoff, cleared of division.
It applies directly whenever the input mass is less than one. -/
theorem estimate (hr : 0 ≤ r) (x : Nat → L) (n : Nat) :
    (1-mass r x n)*mass r (err x) n ≤ mass r x n := by
  cases n with
  | zero =>
    simp only [mass,initial,mul_zero]
    exact IsPreorder.le_refl _
  | succ n =>
    have mono : mass r (err x) n ≤ mass r (err x) (n+1) := by
      unfold mass
      rw [last]
      have := weight_nonneg hr (err x) n
      grind
    have h := OrderedRing.mul_le_mul_of_nonneg_left mono (mass_nonneg hr x (n+1))
    have z := estimate_next hr x n
    rw [Ring.sub_eq_add_neg,right_distrib,one_mul,Ring.neg_mul]
    grind

theorem twice (hr : 0 ≤ r) (x : Nat → L) (n : Nat)
    (h : mass r x n + mass r x n ≤ 1) :
    mass r (err x) n ≤ mass r x n + mass r x n := by
  have z := estimate hr x n
  have t := OrderedRing.mul_le_mul_of_nonneg_right h (mass_nonneg hr (err x) n)
  rw [right_distrib,one_mul] at t
  rw [Ring.sub_eq_add_neg,right_distrib,one_mul,Ring.neg_mul] at z
  grind

/-- A fixed bound b ≤ 1/2 for all input partial masses implies a fixed
bound 2b for the entire inverse correction, at the same weight. -/
theorem uniform (hr : 0 ≤ r) {x : Nat → L} {b : L} (hb : b+b ≤ 1)
    (h : ∀ n, mass r x n ≤ b) (n : Nat) : mass r (err x) n ≤ b+b := by
  have t := OrderedAdd.add_le_add (h n) (h n)
  exact IsPreorder.le_trans _ _ _ (twice hr x n (IsPreorder.le_trans _ _ _ t hb)) t

theorem neumann {x : Nat → L} (ha : 0 < a) (h : Delay a x)
    (i : Integral x) (hr : 0 ≤ r) {b : L} (hb : b+b ≤ 1)
    (m : ∀ n, mass r x n ≤ b) :
    ∃ y : Nat → L, Delay a y ∧ Integral y ∧ Integral (plus y) ∧
      mul (plus x) (plus y) = unit L ∧ mul (plus y) (plus x) = unit L ∧
      ∀ n, mass r y n ≤ b+b :=
  ⟨err x,delay h,integral i,integral_plus (integral i),inverse (h 0 ha),inverse_left (h 0 ha),
    uniform hr hb m⟩


theorem mass_add (hr : 0 ≤ r) (x y : Nat → L) (n : Nat) :
    mass r (fun i => x i+y i) n ≤ mass r x n+mass r y n := by
  unfold mass
  rw [←total_add]
  apply monotone
  intro i _
  have t := OrderedRing.mul_le_mul_of_nonneg_right (mag_add (x i) (y i)) (power_nonneg hr i)
  rw [right_distrib] at t
  exact t

theorem mass_product (hr : 0 ≤ r) {x : Nat → L} (h : x 0 = 0) (y : Nat → L) (n : Nat) :
    mass r (mul x y) n ≤ mass r x n * mass r y n := by
  rw [lower_eq x y h]
  cases n with
  | zero =>
    simp only [mass,initial,mul_zero]
    exact IsPreorder.le_refl _
  | succ n =>
    have mono : mass r y n ≤ mass r y (n+1) := by
      unfold mass
      rw [last]
      have := weight_nonneg hr y n
      grind
    have t := OrderedRing.mul_le_mul_of_nonneg_left mono (mass_nonneg hr x (n+1))
    have z := triangle (weight_nonneg hr x) (weight_nonneg hr y) n
    exact IsPreorder.le_trans _ _ _ (monotone (fun i _ => weighted hr x y i))
      (IsPreorder.le_trans _ _ _ z t)

/-- Entry of the corrected error when a column of I+E is divided by a
determinant 1+x. The diagonal entry includes the added reciprocal error. -/
def column (diag : Bool) (x e : Nat → L) (n : Nat) :=
  e n + (if diag then err x n else 0) + mul (err x) e n

omit [LE L] [LT L] [IsLinearOrder L] [LawfulOrderLT L] [OrderedRing L] [DecidableLE L] in
theorem column_eq (diag : Bool) (x e : Nat → L) (n : Nat) :
    (if diag then unit L n else 0) + column diag x e n =
    mul (fun i => (if diag then unit L i else 0) + e i) (plus (err x)) n := by
  rw [comm]
  cases diag with
  | true =>
    change unit L n + (e n + err x n + mul (err x) e n) =
      mul (plus (err x)) (plus e) n
    rw [expand]
    grind
  | false =>
    have eq : (fun i => (if false = true then unit L i else 0) + e i) = e := by
      funext i; simp only [Bool.false_eq_true,if_false,AddCommMonoid.zero_add]
    rw [eq]
    have w : mul (plus (err x)) e n = mul (unit L) e n + mul (err x) e n := by
      unfold mul plus
      simp only [right_distrib]
      exact total_add _ _ _
    rw [w,unit_mul]
    simp only [column,Bool.false_eq_true,if_false,add_zero,AddCommMonoid.zero_add]

omit [LE L] [LT L] [IsLinearOrder L] [LawfulOrderLT L] [OrderedRing L] [DecidableLE L] in
theorem column_delay {x e : Nat → L} (diag : Bool) (h : Delay a x) (g : Delay a e) :
    Delay a (column diag x e) := by
  intro n hn
  have t := delay h
  have z : mul (err x) e n = 0 := by
    apply sum_zero
    intro i
    dsimp only
    rw [t _ (by omega),zero_mul]
  rw [column,g n hn,t n hn,z]
  simp [add_zero]

theorem column_bound (hr : 0 ≤ r) (diag : Bool) {x : Nat → L} (hx : x 0 = 0)
    (e : Nat → L) (n : Nat) :
    mass r (column diag x e) n ≤ mass r e n + mass r (err x) n +
      mass r (err x) n * mass r e n := by
  have h0 := delay (a:=1) (x:=x) (by intro i hi; rw [show i=0 by omega,hx]) 0 (by omega)
  have z : mass r (fun i => if diag then err x i else 0) n ≤ mass r (err x) n := by
    cases diag
    · have eq : mass r (fun _ => 0) n = 0 := by
        apply sum_zero
        intro i
        simp only [weight,magnitude,if_pos (show (0:L) ≤ 0 from IsPreorder.le_refl _),zero_mul]
      change mass r (fun _ => 0) n ≤ _
      rw [eq]
      exact mass_nonneg hr _ _
    · exact IsPreorder.le_refl _
  apply IsPreorder.le_trans _ _ _ (mass_add hr _ _ n)
  exact OrderedAdd.add_le_add (IsPreorder.le_trans _ _ _ (mass_add hr _ _ n)
    (OrderedAdd.add_le_add (IsPreorder.le_refl _) z)) (mass_product hr h0 e n)

end Estimates

theorem integral_product {x y : Nat → K} (h : Integral x) (g : Integral y) :
    Integral (mul x y) := by
  intro n
  apply sum_integral
  intro i
  obtain ⟨a,u⟩ := h (n-i.val)
  obtain ⟨b,v⟩ := g i.val
  exact ⟨a*b,by dsimp only; rw [u,v,Ring.intCast_mul]⟩

theorem integral_of_plus {x : Nat → K} (h : Integral (plus x)) :
    Integral x := by
  intro n
  obtain ⟨a,e⟩ := h n
  rw [plus,unit] at e
  split at e
  · exact ⟨a-1,by rw [Ring.intCast_sub,Ring.intCast_one]; grind⟩
  · exact ⟨a,by rw [←e,add_comm,add_zero]⟩

theorem column_integral {L : Type} [CommRing L] {x : Nat → L} (h : Integral (plus x))
    (diag : Bool) {z : Nat → L} (t : Integral z) : Integral (column diag x z) := by
  have inv := integral_plus (integral (integral_of_plus h))
  have g : Integral (fun i => (if diag then unit L i else 0)+z i) := by
    cases diag
    · simpa only [Bool.false_eq_true,if_false,AddCommMonoid.zero_add] using t
    · exact integral_plus t
  have w := integral_product g inv
  have e : Integral (fun i => (if diag then unit L i else 0) + column diag x z i) :=
    fun i => by dsimp only; rw [column_eq]; exact w i
  cases diag
  · simpa only [Bool.false_eq_true,if_false,AddCommMonoid.zero_add] using e
  · exact integral_of_plus e

end SFTDimension.SeriesInverse

import Std

/-!
Successive coefficient rounding for matrix series, §5.2 of the exact
endpoints argument. Only the initial integrality correction is needed
here. The input is the full series P with P(0) = I. At time n all
coefficients of E of degree strictly below n are already fixed. The
new coefficient in P(I+E) comes with multiplier I.

The scalar API takes an ordered ring with a half and a floor operation.
It specializes to the executable rational instance below. The error
and its degreewise bounds do not depend on the input norm.
-/
namespace SFTDimension.IntegralRounding
open Lean.Grind Semiring Std
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Ring K] {d a n : Nat}

/-- A half and the two defining inequalities of the floor. -/
structure Floor (K : Type) [Ring K] [LE K] [LT K] where
  half : K
  twice : half + half = 1
  floor : K → Int
  le : ∀ x i, i ≤ floor x ↔ (i : K) ≤ x
  lt : ∀ x i, floor x < i ↔ x < (i : K)

def rational : Floor Rat where
  half := 1/2
  twice := by grind
  floor := Rat.floor
  le _ _ := Rat.le_floor_iff
  lt _ _ := Rat.floor_lt_iff

namespace Floor
variable [LE K] [LT K] (F : Floor K)

def nearest (x : K) := F.floor (x+F.half)
def adjust (x : K) := (F.nearest x : K) - x

theorem done (x : K) : x + F.adjust x = (F.nearest x : K) := by
  unfold adjust
  grind

variable [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem bound (x : K) : -F.half < F.adjust x ∧ F.adjust x ≤ F.half := by
  have t := (F.le (x+F.half) _).mp (Int.le_refl _)
  have u := (F.lt (x+F.half) (F.floor (x+F.half)+1)).mp (by omega)
  rw [Ring.intCast_add,Ring.intCast_one] at u
  unfold adjust nearest
  have := F.twice
  grind

theorem fixed (i : Int) : F.adjust i = 0 := by
  have h := F.twice
  have hu : (0:K) < 1 := OrderedRing.zero_lt_one
  have lo : i ≤ F.nearest i := (F.le _ _).mpr (by grind)
  have hi : F.nearest i < i+1 := (F.lt _ _).mpr (by
    rw [Ring.intCast_add,Ring.intCast_one]; grind)
  have eq : F.nearest i = i := by omega
  rw [adjust,eq]
  grind

theorem zero : F.adjust 0 = 0 := by simpa only [Ring.intCast_zero] using F.fixed 0

end Floor

abbrev Matrix (K : Type) (d : Nat) := Fin d → Fin d → K
abbrev Series (K : Type) (d : Nat) := Nat → Matrix K d

def sum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | m+1, f => sum m (fun i => f i.castSucc) + f (Fin.last m)

theorem sum_zero (f : Fin n → K) (h : ∀ i, f i = 0) : sum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih _ (fun i => h i.castSucc),h,add_zero]

theorem sum_add (f g : Fin n → K) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rw [sum,sum,sum,add_zero]
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sum_pick (j : Fin n) (x : K) :
    sum n (fun i => if i=j then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [sum]
    cases j using Fin.lastCases with
    | last =>
      have ne (i : Fin n) : i.castSucc ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc,Fin.val_last] at this
        omega
      rw [sum_zero _ (fun i => if_neg (ne i)),if_pos rfl,add_comm,add_zero]
    | cast j =>
      have ne : Fin.last n ≠ j.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc,Fin.val_last] at this
        omega
      simp only [Fin.castSucc_inj,ih,if_neg ne,add_zero]

def ident (K : Type) [Ring K] (d : Nat) : Matrix K d :=
  fun i j => if i=j then 1 else 0

def mul (M N : Matrix K d) : Matrix K d :=
  fun i j => sum d (fun k => M i k * N k j)

theorem mul_zero (M : Matrix K d) (i j) : mul M (fun _ _ => 0) i j = 0 :=
  sum_zero _ (fun _ => Semiring.mul_zero _)

theorem mul_ident (M : Matrix K d) (i j) : mul M (ident K d) i j = M i j := by
  unfold mul
  have eq : (fun k => M i k * ident K d k j) = (fun k => if k=j then M i j else 0) := by
    funext k
    unfold ident
    split
    · subst k; rw [mul_one]
    · rw [Semiring.mul_zero]
  rw [eq,sum_pick]

theorem ident_mul (M : Matrix K d) (i j) : mul (ident K d) M i j = M i j := by
  unfold mul
  have eq : (fun k => ident K d i k * M k j) = (fun k => if k=i then M i j else 0) := by
    funext k
    unfold ident
    by_cases h : k=i
    · subst k; simp [one_mul]
    simp only [if_neg h,if_neg (Ne.symm h),zero_mul]
  rw [eq,sum_pick]

theorem mul_add (M N L : Matrix K d) (i j) :
    mul M (fun r s => N r s + L r s) i j = mul M N i j + mul M L i j := by
  unfold mul
  simp only [left_distrib]
  exact sum_add _ _


/-- The constant identity, and addition of a perturbation to it. -/
def one (K : Type) [Ring K] (d : Nat) : Series K d :=
  fun n => if n = 0 then ident K d else fun _ _ => 0

def plus (E : Series K d) : Series K d :=
  fun n i j => one K d n i j + E n i j

/-- Full Cauchy product, including both endpoints of the convolution. -/
def product (P Q : Series K d) : Series K d :=
  fun n i j => sum (n+1) fun k => mul (P (n-k.val)) (Q k.val) i j

def Delay (a : Nat) (E : Series K d) : Prop :=
  ∀ n, n < a → ∀ i j, E n i j = 0

def Integral (P : Series K d) : Prop :=
  ∀ n i j, ∃ z : Int, P n i j = ↑z

/-- The part depending exclusively on the previously rounded entries. -/
def before (P : Series K d) (n : Nat) (earlier : Fin n → Matrix K d) : Matrix K d :=
  fun i j => P n i j + sum n (fun k => mul (P (n-k.val)) (earlier k) i j)

theorem before_zero (P : Series K d) (n : Nat) (earlier : Fin n → Matrix K d)
    (h : ∀ k i j, earlier k i j = 0) : before P n earlier = P n := by
  funext i j
  have t (k) : earlier k = fun _ _ => 0 := funext fun a => funext (h k a)
  unfold before
  rw [sum_zero _ (fun k => by rw [t k,mul_zero]),add_zero]

theorem product_one (P : Series K d) (n : Nat) (i j) :
    product P (one K d) n i j = P n i j := by
  have eq : (fun k : Fin (n+1) => mul (P (n-k.val)) (one K d k.val) i j) =
      fun k => if k=0 then P n i j else 0 := by
    funext k
    by_cases h : k=0
    · subst k
      simp only [one,Fin.val_zero,if_true,Nat.sub_zero,mul_ident]
    · have h' : k.val ≠ 0 := fun e => h (Fin.ext e)
      rw [one,if_neg h',mul_zero,if_neg h]
  rw [product,eq,sum_pick]

/-- At the new index the unknown is multiplied on the left by I. -/
theorem triangular (P E : Series K d) (h : P 0 = ident K d) (n : Nat) (i j) :
    product P (plus E) n i j =
      before P n (fun k => E k.val) i j + E n i j := by
  have e : product P (plus E) n i j =
      product P (one K d) n i j + product P E n i j := by
    unfold product plus
    simp only [mul_add]
    exact sum_add _ _
  rw [e,product_one,product,sum,Fin.val_last,Nat.sub_self,h,ident_mul,
    before,add_assoc]
  rfl

variable [LE K] [LT K] (F : Floor K)

/-- The same recursion computes a consistent correction at every cutoff.
In particular its choice at degree n does not look at the tail of P. -/
def error (P : Series K d) (n : Nat) : Matrix K d :=
  fun i j => F.adjust (before P n (fun k => error P k.val) i j)
termination_by n
decreasing_by exact k.isLt

def rounded (P : Series K d) : Series Int d :=
  fun n i j => F.nearest (before P n (fun k => error F P k.val) i j)

theorem coefficient (P : Series K d) (h : P 0 = ident K d) (n : Nat) (i j) :
    product P (plus (error F P)) n i j = ↑(rounded F P n i j) := by
  rw [triangular _ _ h,error.eq_def F P n]
  exact F.done _

theorem integral (P : Series K d) (h : P 0 = ident K d) :
    Integral (product P (plus (error F P))) :=
  fun n i j => ⟨_,coefficient F P h n i j⟩

theorem causal {P Q : Series K d} (h : ∀ k, k ≤ n → P k = Q k) :
    error F P n = error F Q n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have t : (fun k : Fin n => error F P k.val) = (fun k => error F Q k.val) :=
      funext fun k => ih _ k.isLt (fun i a => h i (by omega))
    have s : before P n (fun k => error F P k.val) =
        before Q n (fun k => error F Q k.val) := by
      rw [t]
      unfold before
      simp only [h _ (Nat.le_refl n),h _ (Nat.sub_le n _)]
    funext i j
    rw [error.eq_def F P n,error.eq_def F Q n,s]


variable [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem small (P : Series K d) (n : Nat) (i j) :
    -F.half < error F P n i j ∧ error F P n i j ≤ F.half := by
  rw [error.eq_def]
  exact F.bound _

/-- All integral prefixes, including a delayed identity prefix, are
preserved exactly regardless of the coefficients above the cutoff. -/
theorem prefix_fixed (P : Series K d)
    (h : ∀ k, k ≤ n → ∀ i j, ∃ z : Int, P k i j = ↑z) (i j) :
    error F P n i j = 0 := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    rw [error.eq_def,before_zero _ _ _ (fun k r s => ih k.val k.isLt
      (fun m u => h m (by omega)) r s)]
    obtain ⟨z,e⟩ := h n (Nat.le_refl _) i j
    rw [e,F.fixed]

theorem fixed (P : Series K d) (h : Integral P) :
    error F P = fun _ _ _ => 0 :=
  funext fun _ => funext fun i => funext fun j => prefix_fixed F P (fun k _ => h k) i j

theorem unchanged (P : Series K d) (h : Integral P) :
    product P (plus (error F P)) = P := by
  have t : plus (error F P) = one K d := by
    funext n i j
    rw [plus,fixed F P h,add_zero]
  rw [t]
  exact funext fun n => funext fun i => funext fun j => product_one P n i j

theorem delayed (P : Series K d) (h : Delay a P) :
    Delay a (error F (plus P)) := by
  intro n hn i j
  apply prefix_fixed
  intro k hk r s
  rw [plus,h _ (by omega),add_zero]
  unfold one
  split
  · unfold ident
    split
    · exact ⟨1,Ring.intCast_one.symm⟩
    · exact ⟨0,Ring.intCast_zero.symm⟩
  · exact ⟨0,Ring.intCast_zero.symm⟩

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [LT K] [LE K] in
theorem origin (P : Series K d) (ha : 0 < a) (h : Delay a P) :
    plus P 0 = ident K d := by
  funext i j
  rw [plus,h _ ha,add_zero,one,if_pos rfl]

/-- Initial rounding, with one correction for the entire formal series. -/
theorem successive (P : Series K d) (ha : 0 < a) (h : Delay a P) :
    ∃ E : Series K d, Delay a E ∧
      (∀ n i j, -F.half < E n i j ∧ E n i j ≤ F.half) ∧
      Integral (product (plus P) (plus E)) ∧
      (Integral (plus P) → E = fun _ _ _ => 0) :=
  ⟨error F (plus P),delayed F P h,small F _,integral F _ (origin P ha h),fixed F _⟩

theorem unique_scalar (x e : K) (he : -F.half < e ∧ e ≤ F.half)
    (hi : ∃ z : Int, x+e = ↑z) : F.adjust x = e := by
  obtain ⟨z,hz⟩ := hi
  have t := F.twice
  have lo : z ≤ F.nearest x := (F.le _ _).mpr (by grind)
  have up : F.nearest x < z+1 := (F.lt _ _).mpr (by
    rw [Ring.intCast_add,Ring.intCast_one]; grind)
  have eq : F.nearest x = z := by omega
  rw [Floor.adjust,eq]
  grind

/-- The half-open interval fixes all ties, even when the candidate
correction was not assumed to be delayed. -/
theorem unique (P E : Series K d) (h : P 0 = ident K d)
    (he : ∀ n i j, -F.half < E n i j ∧ E n i j ≤ F.half)
    (hi : Integral (product P (plus E))) : error F P = E := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have t : (fun k : Fin n => error F P k.val) = (fun k => E k.val) :=
      funext fun k => ih _ k.isLt
    funext i j
    rw [error.eq_def,t]
    apply unique_scalar F _ _ (he _ _ _)
    rw [←triangular _ _ h]
    exact hi _ _ _

section Norm
variable [DecidableLE K]

def magnitude (x : K) := if 0 ≤ x then x else -x

/-- Entry norm through the cutoff, with r = 1/β. -/
def mass (E : Series K d) (r : K) (i j : Fin d) (n : Nat) :=
  sum n (fun k => magnitude (E k.val i j) * r^k.val)

omit [DecidableLE K] in
theorem power_nonneg {r : K} (hr : 0 ≤ r) (n : Nat) : 0 ≤ r^n := by
  induction n with
  | zero => rw [pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih => rw [pow_succ]; exact OrderedRing.mul_nonneg ih hr

theorem mass_zero (E : Series K d) (h : Delay a E) (r : K) (i j) (le : n ≤ a) :
    mass E r i j n = 0 := by
  apply sum_zero
  intro k
  rw [h _ (by omega),magnitude,if_pos (by grind),zero_mul]

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mass_succ (E : Series K d) (r : K) (i j) (n : Nat) :
    mass E r i j (n+1) = mass E r i j n + magnitude (E n i j)*r^n := by
  rw [mass,sum]
  rfl

theorem mass_bound (E : Series K d) (h : Delay a E)
    (b : ∀ n i j, -F.half < E n i j ∧ E n i j ≤ F.half)
    {r : K} (hr : 0 ≤ r) (lt : r < 1) (i j) (n : Nat) :
    (mass E r i j n + mass E r i j n)*(1-r) ≤ r^a := by
  by_cases le : a ≤ n
  · have aux : (mass E r i j n + mass E r i j n)*(1-r) + r^n ≤ r^a := by
      induction le with
      | refl =>
        rw [mass_zero E h _ _ _ (Nat.le_refl _),add_zero,zero_mul,add_comm,add_zero]
        exact Std.IsPreorder.le_refl _
      | @step n _ ih =>
        have u : magnitude (E n i j) + magnitude (E n i j) ≤ 1 := by
          have := F.twice
          have := b n i j
          unfold magnitude
          split <;> grind
        have v := OrderedRing.mul_le_mul_of_nonneg_right u (power_nonneg hr n)
        rw [right_distrib,one_mul] at v
        have w := OrderedRing.mul_le_mul_of_nonneg_right v (show 0 ≤ 1-r by grind)
        have g : r^n*(1-r) + r^(n+1) = r^n := by
          rw [pow_succ,Ring.sub_eq_add_neg,left_distrib,mul_one,Ring.mul_neg]
          grind
        rw [mass_succ]
        simp only [right_distrib] at ih w ⊢
        grind
    have := power_nonneg hr n
    grind
  rw [mass_zero E h _ _ _ (by omega),add_zero,zero_mul]
  exact power_nonneg hr _

omit [DecidableLE K] in
private theorem sum_bound {v : K} (f : Fin n → K) (r : K)
    (b : ∀ i, (f i+f i)*(1-r) ≤ v) :
    (sum n f + sum n f)*(1-r) ≤ (n : K)*v := by
  induction n with
  | zero =>
    rw [sum,add_zero,zero_mul,Semiring.natCast_zero,zero_mul]
    exact Std.IsPreorder.le_refl _
  | succ n ih =>
    have u := ih (fun i => f i.castSucc) (fun i => b i.castSucc)
    have w := b (Fin.last n)
    rw [sum,natCast_succ,right_distrib ((n : K)) 1,one_mul]
    simp only [right_distrib] at u w ⊢
    grind

def rowMass (E : Series K d) (r : K) (i : Fin d) (n : Nat) :=
  sum d (fun j => mass E r i j n)

/-- Uniform geometric estimate in the maximum row norm, stated for
all partial sums. Multiplying out 2(1−r) avoids division. -/
theorem estimate (P : Series K d) (h : Delay a P)
    {r : K} (hr : 0 ≤ r) (lt : r < 1) (i : Fin d) (n : Nat) :
    let M := rowMass (error F (plus P)) r i n
    (M+M)*(1-r) ≤ (d : K)*r^a :=
  sum_bound (fun j => mass (error F (plus P)) r i j n) r
    (fun j => mass_bound F _ (delayed F P h) (small F _) hr lt i j n)

end Norm

end SFTDimension.IntegralRounding

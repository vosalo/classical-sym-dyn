import SFTDimension.SeriesElimination

/-!
The four labels for the two-coordinate pivot correction in §5.2.

Write x = t^a v and u = t^a. Dividing by the monomial moves the
weighted mass at cutoff n to that at cutoff a+n, with the exact factor
r^a. The hypotheses on b and c make the bound on all four labels
independent of coefficients above the current cutoff.
-/

namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
open IntegralRounding (sum sum_zero sum_pick magnitude power_nonneg)

variable {K : Type} [CommRing K] {a : Nat}

/-- The series t^a. -/
def powerTerm (K : Type) [CommRing K] (a : Nat) (k : Nat) : K :=
  if k=a then 1 else 0

def dropTerm (a : Nat) (x : Nat → K) (k : Nat) := x (a+k)

theorem powerTerm_delay (K : Type) [CommRing K] (a : Nat) :
    Delay a (powerTerm K a) := by
  intro k hk
  exact if_neg (by omega)

theorem powerTerm_integral (K : Type) [CommRing K] (a : Nat) :
    Integral (powerTerm K a) := by
  intro k
  rw [powerTerm]
  split
  · exact ⟨1,Ring.intCast_one.symm⟩
  · exact ⟨0,Ring.intCast_zero.symm⟩

theorem dropTerm_delay {x : Nat → K} (h : Delay (a+a) x) :
    Delay a (dropTerm a x) := fun _ hk => h _ (by omega)

theorem powerTerm_drop {x : Nat → K} (h : Delay a x) :
    mul (powerTerm K a) (dropTerm a x) = x := by
  rw [comm]
  funext n
  by_cases hn : a ≤ n
  · let k : Fin (n+1) := ⟨a,by omega⟩
    have eq (i : Fin (n+1)) :
        dropTerm a x (n-i.val) * powerTerm K a i.val = if i=k then x n else 0 := by
      by_cases hi : i=k
      · subst i
        rw [if_pos rfl,powerTerm,if_pos (show k.val = a from rfl),mul_one,
          dropTerm,show a+(n-k.val) = n by unfold k; dsimp; omega]
      rw [powerTerm,if_neg (show i.val ≠ a from fun g => hi (Fin.ext g)),mul_zero,if_neg hi]
    rw [mul,total]
    simp only [eq,sum_pick]
  rw [h _ (by omega)]
  apply sum_zero
  intro i
  dsimp only
  rw [powerTerm,if_neg (show i.val ≠ a by omega),mul_zero]

theorem negative_integral {x : Nat → K} (h : Integral x) :
    Integral (fun k => -x k) := by
  intro k
  obtain ⟨z,e⟩ := h k
  exact ⟨-z,by dsimp only; rw [e,Ring.intCast_neg]⟩

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b c : K}

def Cheap (a : Nat) (r b : K) (x : Nat → K) :=
  Delay a x ∧ Integral x ∧ ∀ n, mass r x n ≤ b

theorem powerTerm_mass (hr : 0 ≤ r) (a n : Nat) :
    mass r (powerTerm K a) n ≤ r^a := by
  by_cases ha : a < n
  · let k : Fin n := ⟨a,ha⟩
    have eq (i : Fin n) : weight r (powerTerm K a) i.val =
        if i=k then r^a else 0 := by
      by_cases hi : i=k
      · subst i
        rw [if_pos rfl,weight,powerTerm,if_pos (show k.val = a from rfl),
          magnitude,if_pos OrderedRing.zero_le_one,one_mul]
      rw [if_neg hi,weight,powerTerm,if_neg (show i.val ≠ a from fun g => hi (Fin.ext g)),
        magnitude,if_pos (by grind),zero_mul]
    rw [mass,total]
    simp only [eq,sum_pick]
    exact IsPreorder.le_refl _
  have z : mass r (powerTerm K a) n = 0 := by
    apply sum_zero
    intro i
    rw [weight,powerTerm,if_neg (show i.val ≠ a by omega),magnitude,if_pos (by grind),zero_mul]
  rw [z]
  exact power_nonneg hr a

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem dropTerm_mass {x : Nat → K} (h : Delay a x) (r : K) (n : Nat) :
    mass r (dropTerm a x) n * r^a = mass r x (a+n) := by
  induction n with
  | zero =>
    rw [mass,initial,zero_mul,Nat.add_zero]
    symm
    apply sum_zero
    intro i
    rw [weight,h _ i.isLt,magnitude]
    split
    · rw [zero_mul]
    rw [show -(0:K) = 0 by grind,zero_mul]
  | succ n ih =>
    unfold mass at *
    rw [last,Nat.add_succ,last,right_distrib,ih,weight,dropTerm,weight,
      mul_assoc,←pow_add,Nat.add_comm n a]

theorem dropTerm_bound {x : Nat → K} (h : Delay a x) (hr : 0 < r)
    (bc : b ≤ r^a*c) (mx : ∀ n, mass r x n ≤ b) (n : Nat) :
    mass r (dropTerm a x) n ≤ c := by
  have pos (k : Nat) : 0 < r^k := by
    induction k with
    | zero => rw [pow_zero]; exact OrderedRing.zero_lt_one
    | succ k ih => rw [pow_succ]; exact OrderedRing.mul_pos ih hr
  apply Classical.byContradiction
  intro bad
  have t := OrderedRing.mul_lt_mul_of_pos_right
    (show c < mass r (dropTerm a x) n by grind) (pos a)
  rw [dropTerm_mass h,CommSemiring.mul_comm c] at t
  have := mx (a+n)
  grind

theorem negative_mass (r : K) (x : Nat → K) (n : Nat) :
    mass r (fun k => -x k) n = mass r x n := by
  unfold mass
  apply total_congr
  intro k _
  rw [weight,weight,mag_neg]

theorem plus_mass (hr : 0 ≤ r) (x : Nat → K) (n : Nat) :
    mass r (plus x) n ≤ 1 + mass r x n :=
  IsPreorder.le_trans _ _ _ (mass_add hr (unit K) x n)
    (OrderedAdd.add_le_add (mass_unit _ _) (IsPreorder.le_refl _))


/-- Multiplication by a unit with perturbation of mass at most one
costs at most a factor of two. -/
theorem cheap_mul_plus {v x : Nat → K} (ha : 0 < a) (hr : 0 ≤ r)
    (hv : Cheap a r c v) (ix : Integral x) (mx : ∀ n, mass r x n ≤ 1) :
    Cheap a r (c+c) (mul v (plus x)) := by
  refine ⟨delayed_mul hv.1 _,integral_product hv.2.1 (integral_plus ix),?_⟩
  intro n
  have t := OrderedAdd.add_le_add (show (1:K) ≤ 1 from IsPreorder.le_refl _) (mx n)
  have g := entry_bound hr (hv.1 0 ha) (hv.2.2 n)
    (IsPreorder.le_trans _ _ _ (plus_mass hr x n) t)
  rw [left_distrib,mul_one] at g
  exact g

theorem cheap_neg {v : Nat → K} (h : Cheap a r c v) : Cheap a r c (fun k => -v k) := by
  refine ⟨?_,negative_integral h.2.1,fun n => ?_⟩
  · intro k hk
    dsimp only
    rw [h.1 k hk]
    grind
  rw [negative_mass]
  exact h.2.2 n

theorem cheap_pivot {u x : Nat → K} (ha : 0 < a) (hr : 0 ≤ r)
    (hu : Cheap a r c u) (ix : Integral x) (tiny : b+b ≤ 1) (mx : ∀ n, mass r x n ≤ b) :
    Cheap a r (c+c) (pivot u (plus x)) := by
  have eq : (fun k => plus x k - unit K k) = x := by
    funext k
    unfold plus
    grind
  rw [pivot,eq]
  exact cheap_mul_plus ha hr (cheap_neg hu) (SeriesInverse.integral ix)
    (fun n => IsPreorder.le_trans _ _ _ (uniform hr tiny mx n) tiny)

/-- Factor x at delay a. All four labels have half the original
delay and a common bound independent of the cutoff. -/
theorem cheap_pair {x : Nat → K} {a : Nat} {r b c : K}
    (ha : 0 < a) (hr : 0 < r) (lt : r < 1) (bp : 0 ≤ b) (tiny : b+b ≤ 1)
    (rc : r^a ≤ c) (bc : b ≤ r^a*c) (dx : Delay (a+a) x) (ix : Integral x)
    (mx : ∀ n, mass r x n ≤ b) :
    ∃ u v z w, plus (mul u v) = plus x ∧ Cheap a r (c+c) u ∧ Cheap a r (c+c) v ∧
      Cheap a r (c+c) z ∧ Cheap a r (c+c) w ∧
      mul z (plus x) = (fun t => -u t) ∧ w = (fun t => -mul v (plus x) t) := by
  have interval : 0 < r ∧ r < 1 := ⟨hr,lt⟩
  have nonneg : 0 ≤ r := by grind
  have cp := IsPreorder.le_trans _ _ _ (power_nonneg nonneg a) rc
  have less : Delay a x := fun k h => dx k (by omega)
  let u := powerTerm K a
  let v := dropTerm a x
  have hu : Cheap a r c u := ⟨powerTerm_delay K a,powerTerm_integral K a,
    fun n => IsPreorder.le_trans _ _ _ (powerTerm_mass nonneg a n) rc⟩
  have hv : Cheap a r c v := ⟨dropTerm_delay dx,(fun n => ix (a+n)),dropTerm_bound less interval.1 bc mx⟩
  have weaken (y : Nat → K) (h : Cheap a r c y) : Cheap a r (c+c) y :=
    ⟨h.1,h.2.1,fun n => IsPreorder.le_trans _ _ _ (h.2.2 n) (by grind)⟩
  have z := cheap_pivot ha nonneg hu ix tiny mx
  have small := OrderedAdd.add_le_add (IsPreorder.le_refl b) bp
  rw [add_zero] at small
  have w := cheap_neg (cheap_mul_plus ha nonneg hv ix
    (fun n => IsPreorder.le_trans _ _ _ (mx n) (IsPreorder.le_trans _ _ _ small tiny)))
  refine ⟨u,v,_,_,congrArg plus (powerTerm_drop less),weaken _ hu,weaken _ hv,z,w,?_,rfl⟩
  have origin : plus x 0 = 1 := by rw [plus,less _ ha,add_zero]; rfl
  funext t
  have e : u t + mul (pivot u (plus x)) (plus x) t = 0 :=
    congrFun (pivot_cancel u (plus x) origin) t
  grind

end SFTDimension.SeriesDeterminant

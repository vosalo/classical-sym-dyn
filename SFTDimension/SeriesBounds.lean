import SFTDimension.SeriesElimination

/-!
Quantitative Gaussian elimination in any commutative ordered ring
of coefficients. Bounds on weighted masses refer to all truncations.
The scalar estimate grows by at most five at each row operation.
-/
namespace SFTDimension.SeriesDeterminant
open Lean.Grind Semiring Std SeriesInverse
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [CommRing K] {d a n m : Nat}

def diff (M : Mat K d) : Mat K d :=
  fun i j l => M i j l - (if i = j then unit K l else 0)

theorem diff_away (X : Mat K d) {i j : Fin d} (ne : i ≠ j) :
    diff X i j = X i j := by
  funext k
  rw [diff,if_neg ne]
  grind

theorem diff_at (X : Mat K d) (i : Fin d) : plus (diff X i i) = X i i := by
  funext k
  rw [plus,diff,if_pos rfl]
  grind

theorem diff_shear (X : Mat K d) (i j b : Fin d) (x : Nat → K) :
    diff (addRow X i j x) i b = fun n => diff X i b n + mul x (X j b) n := by
  funext k
  rw [diff,addRow,if_pos rfl,diff]
  grind

theorem diff_zero {M : Mat K d} (h : DeepMatrix a M) (i j : Fin d) :
    Delay a (diff M i j) := by
  intro l hl
  rw [diff,h i j l hl]
  grind

def timesFive (b : K) := b + ((b+b)+(b+b))
def grow : Nat → K → K
  | 0,b => b
  | n+1,b => timesFive (grow n b)

theorem grow_add (n m : Nat) (b : K) : grow (n+m) b = grow m (grow n b) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,grow,ih,grow.eq_2]

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
  [DecidableLE K] {r b c : K} {M D : Mat K d}

omit [DecidableLE K] in
theorem grow_up (p : 0 ≤ b) (n : Nat) : b ≤ grow n b := by
  induction n with
  | zero => exact IsPreorder.le_refl _
  | succ n ih =>
    rw [grow,timesFive]
    grind

def Radius (r b : K) (M : Mat K d) := ∀ n, Bounded r b n (diff M)

theorem pivot_bound (hr : 0 ≤ r) (t : b+b ≤ 1) (u : Radius r b M)
    {i j : Fin d} (ne : i ≠ j) (h : M i j 0 = 0) (n : Nat) :
    mass r (pivot (M i j) (M j j)) n ≤ b+b := by
  have x := u n i j
  rw [diff_away _ ne] at x
  have z : mass r (fun k => -M i j k) n ≤ b := by
    have e := mass_signed r 1 (M i j) n
    change mass r (fun k => signed 1 (M i j k)) n ≤ b
    rwa [e]
  have y := u n j j
  have f := twice hr (diff M j j) n (by grind)
  have s := mass_unit (K:=K) r n
  have w := mass_add hr (unit K) (err (diff M j j)) n
  have g : mass r (plus (err (diff M j j))) n ≤ 1+1 := by unfold plus; grind
  have aux : (fun k => M j j k - unit K k) = diff M j j := by
    funext l; rw [diff,if_pos rfl]
  rw [pivot,aux]
  have l := entry_bound (x:=fun k => -M i j k) hr (by change -M i j 0 = 0; rw [h]; grind) z g
  rw [left_distrib,mul_one] at l
  exact l

theorem full_entry (hr : 0 ≤ r) (t : b+b ≤ 1) (u : Radius r b M)
    (i j : Fin d) (n : Nat) : mass r (M i j) n ≤ 1+1 := by
  have x := u n i j
  by_cases ne : i=j
  · subst j
    rw [←diff_at M i]
    unfold plus
    have := mass_unit (K:=K) r n
    have := mass_add hr (unit K) (diff M i i) n
    grind
  rw [diff_away _ ne] at x
  have := mass_nonneg hr (M i j) n
  grind

theorem next_bound (hr : 0 ≤ r) (p : 0 ≤ b) (t : b+b ≤ 1) (u : Radius r b M)
    {i j : Fin d} (ne : i ≠ j) (h : M i j 0 = 0) :
    Radius r (timesFive b) (addRow M i j (pivot (M i j) (M j j))) := by
  intro n k l
  have x := u n k l
  unfold timesFive
  by_cases hit : k = i
  · subst k
    rw [diff_shear]
    have bnd := entry_bound hr (pivot_zero _ _ h) (pivot_bound hr t u ne h n)
      (full_entry hr t u j l n)
    rw [left_distrib,mul_one] at bnd
    exact IsPreorder.le_trans _ _ _ (mass_add hr _ _ _) (OrderedAdd.add_le_add x bnd)
  have f : diff (addRow M i j (pivot (M i j) (M j j))) k l = diff M k l := by
    funext l; rw [diff,addRow,if_neg hit,diff]
  rw [f]; grind

theorem Sweep.control (s : Sweep a n M D)
    (ha : 0 < a) (hr : 0 ≤ r) (p : 0 ≤ b) (t : grow n b + grow n b ≤ 1) (u : Radius r b M) :
    Radius r (grow n b) D := by
  induction s generalizing b with
  | stay => exact u
  | idle =>
    intro i j k
    have := u i j k
    have := grow_up p 1
    grind
  | root _ ne h =>
    have := grow_up p 1
    exact next_bound hr p (by grind) u ne (h 0 ha)
  | @trans A B D m l _ _ i j =>
    rw [grow_add] at t ⊢
    have := grow_up p m
    have g : 0 ≤ grow m b := by grind
    have := grow_up g l
    exact j g t (i p (by grind) u)

end SFTDimension.SeriesDeterminant

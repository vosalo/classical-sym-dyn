import SFTDimension.ExchangeCount

/-!
For a commuting involution, two exchanged labels have opposite phases.
Each fixed label contributes either zero or, for even n, a half turn.
-/

namespace SFTDimension.ExchangeCount
open Periodic

variable {m n : Nat}

/-- Reading the two coordinates of the square at phase zero. -/
private theorem square_coordinates (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) (i : Fin m) :
    (p.act (atZero h (p.act (atZero h i)).1)).1 = i ∧
    ((p.act (atZero h i)).2.val +
      (p.act (atZero h (p.act (atZero h i)).1)).2.val) % n = 0 := by
  have e := coordinates p hp h (p.act (atZero h i))
  rw [inv] at e
  exact ⟨congrArg Prod.fst e.symm, congrArg (fun x => x.2.val) e.symm⟩

private theorem fixed_phase (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) (i : Fin m)
    (fix : (p.act (atZero h i)).1 = i) (moved : (p.act (atZero h i)).2.val ≠ 0) :
    n % 2 = 0 ∧ (p.act (atZero h i)).2.val = n / 2 := by
  have e := (square_coordinates p hp inv h i).2
  rw [fix] at e
  have lt := (p.act (atZero h i)).2.isLt
  by_cases small : (p.act (atZero h i)).2.val + (p.act (atZero h i)).2.val < n
  · rw [Nat.mod_eq_of_lt small] at e
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small), Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem half_iff (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) (i : Fin m) (r : Nat) :
    ((p.act (atZero h i)).1 = i ∧ (p.act (atZero h i)).2.val ≠ 0 ∧
      r % n = (p.act (atZero h i)).2.val) ↔
    ((p.act (atZero h i)).1 = i ∧ (p.act (atZero h i)).2.val ≠ 0) ∧
      n % 2 = 0 ∧ r % n = n/2 := by
  constructor
  · rintro ⟨fix,moved,e⟩
    obtain ⟨even,turn⟩ := fixed_phase p hp inv h i fix moved
    exact ⟨⟨fix,moved⟩,even,e.trans turn⟩
  · rintro ⟨⟨fix,moved⟩,_,e⟩
    exact ⟨fix,moved,e.trans (fixed_phase p hp inv h i fix moved).2.symm⟩

theorem no_odd (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) (odd : n % 2 = 1) :
    halves p h = 0 := by
  rw [halves, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i _ z
  obtain ⟨fix, moved⟩ := of_decide_eq_true z
  have := (fixed_phase p hp inv h i fix moved).1
  omega

/-! ### Finite sums over the orbit labels -/

private theorem sum_labels (f : Fin m → Nat) :
    sumFirst (extend f) m = ((List.finRange m).map f).sum := by
  have aux (k : Nat) :
      sumFirst (extend f) k = ((List.range k).map (extend f)).sum := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sumFirst, ih, List.range_succ, List.map_append, List.sum_append_nat]
      simp
  have eq : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [aux, ← eq, List.map_map]
  simp [Function.comp_def, extend]

private theorem label_perm (s : Fin m → Fin m) (sq : ∀ i, s (s i) = i) :
    ((List.finRange m).map s).Perm (List.finRange m) := by
  have nd : (List.finRange m).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    simp
    intros
    omega
  have dn : ((List.finRange m).map s).Nodup := by
    apply List.pairwise_map.mpr
    refine nd.imp ?_
    intro i j ne e
    exact ne (by rw [← sq i, ← sq j, e])
  apply List.perm_iff_count.mpr
  intro i
  have mem : i ∈ (List.finRange m).map s :=
    List.mem_map.mpr ⟨s i, List.mem_finRange _, sq i⟩
  simp [dn.count, nd.count, mem, List.mem_finRange]

private theorem mod_total {α : Type} (f g : α → Nat) (l : List α)
    (h : ∀ i, f i % n = g i % n) :
    (l.map f).sum % n = (l.map g).sum % n := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mod, h, ih,
      ← Nat.add_mod]

private theorem total_add {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem count_weight {α : Type} (b : α → Bool) (x : Nat) (l : List α) :
    (l.map (fun i => if b i then x else 0)).sum = x * (l.filter b).length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases e : b i <;> simp [e, ih, Nat.mul_succ, Nat.add_comm]

private theorem cancel_offset {a b k : Nat} (h : 0 < n)
    (eq : (a + k) % n = (b + k) % n) : a % n = b % n := by
  have aux (x) : ((x + k) % n + (n - k % n)) % n = x % n := by
    rw [← Nat.add_mod_mod x k, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt k h)), Nat.add_mod_right]
  rw [← aux a, eq, aux]

/-- At the smaller label in each pair record the phase as a change of
origin. Subtracting that change at the source and adding it at the image
removes both phases. The changes cancel when summed over the labels. -/
theorem phase_involution (p : Perm (Points m n)) (hp : Commutes p)
    (inv : ∀ x, p.act (p.act x) = x) (h : 0 < n) :
    gyration p = ((n/2) * halves p h) % n := by
  let s := fun i : Fin m => (p.act (atZero h i)).1
  let f := fun i : Fin m => (p.act (atZero h i)).2.val
  let b := fun i : Fin m => decide (s i = i ∧ f i ≠ 0)
  let g := fun i : Fin m => if i < s i then f i else 0
  have sq (i) : s (s i) = i := (square_coordinates p hp inv h i).1
  have step (i : Fin m) : (f i + g (s i)) % n =
      ((if b i then n/2 else 0) + g i) % n := by
    by_cases fix : s i = i
    · by_cases moved : f i ≠ 0
      · have turn : f i = n/2 := (fixed_phase p hp inv h i fix moved).2
        have marked : b i = true := decide_eq_true ⟨fix, moved⟩
        rw [if_pos marked, fix, turn]
      · simp [b, fix, g, show f i = 0 by omega]
    · have opp : (f i + f (s i)) % n = 0 := (square_coordinates p hp inv h i).2
      by_cases small : i < s i
      · have large : ¬s i < i := by omega
        simp [b, g, fix, sq, small, large]
      · have large : s i < i := by omega
        simp [b, g, fix, sq, small, large, opp]
  have equal := mod_total (fun i => f i + g (s i))
    (fun i => (if b i then n/2 else 0) + g i) (List.finRange m) step
  have changeOrigin : ((List.finRange m).map (fun i => g (s i))).sum =
      ((List.finRange m).map g).sum := by
    simpa only [List.map_map, Function.comp_def] using ((label_perm s sq).map g).sum_nat
  rw [total_add f (fun i => g (s i)), total_add (fun i => if b i then n/2 else 0) g,
    changeOrigin, count_weight] at equal
  rw [gyration, phaseSum, dif_pos h, sum_labels]
  exact cancel_offset h equal

end SFTDimension.ExchangeCount

import SFTDimension.TranspositionGraph

/-!
# Counting orbit-invariant conditions by least period

An admissible orbit label at period n contributes n distinct points.
Enumerating the labels and phases prevents overcounting from a closed
word that also has a shorter period.
-/

namespace SFTDimension.ExchangeList
open OrbitCount PeriodBound PeriodicAction TranspositionGraph

variable {d n r : Nat} {A : Mat d d} {x : Point A}

/-- A return time is exactly a multiple of the least period. -/
theorem least_dvd (h : Least x n) : x.shift r = x ↔ n ∣ r := by
  have he : x.shift (↑(r % n) : Int) = x.shift r := by
    rw [Int.natCast_emod, reduce h.2.1]
  rw [← he, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro eq
    by_cases hz : r % n = 0
    · exact hz
    · exact (h.2.2 _ (Nat.pos_of_ne_zero hz) (Nat.mod_lt r h.1) eq).elim
  · intro hz
    rw [hz, Int.natCast_zero, shift_zero]

/-- Every point with positive return time has a bounded least period. -/
theorem bounded_of_period (hr : 0 < r) (h : x.shift r = x) :
    ∃ n, 0 < n ∧ n ≤ r ∧ Least x n := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases shorter : ∃ t : Nat, 0 < t ∧ t < r ∧ x.shift t = x
    · obtain ⟨t, ht, lt, ret⟩ := shorter
      obtain ⟨n, hn, le, least⟩ := ih t lt ht ret
      exact ⟨n, hn, by omega, least⟩
    · exact ⟨r, hr, Nat.le_refl _, hr, h, fun t ht lt ret => shorter ⟨t, ht, lt, ret⟩⟩

private theorem nodup_fin (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij eq
  have h := congrArg Fin.val eq
  simp only [List.getElem_finRange, Fin.val_cast] at h
  omega

/-- Count a specified set of orbits at one period by listing every phase. -/
theorem one_period (P : Point A → Prop) (n : Nat) (keep : Fin (count A n) → Bool)
    (spec : ∀ p : Index A n, P (decode A n p).val ↔ keep p.1 = true) :
    HasCount (fun x => Least x n ∧ P x) (n * ((List.finRange (count A n)).filter keep).length) := by
  let labels := (List.finRange (count A n)).filter keep
  let point (i : Fin (count A n)) (t : Fin n) := (decode A n (i,t)).val
  let row (i : Fin (count A n)) := (List.finRange n).map (point i)
  have inj {i j : Fin (count A n)} {s t : Fin n} (eq : point i s = point j t) :
      (i,s) = (j,t) := decode_injective A n (Subtype.ext eq)
  have nd : labels.Nodup := List.Pairwise.filter keep (nodup_fin _)
  have size (xs : List (Fin (count A n))) : (xs.flatMap row).length = n * xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
      simp only [row, List.length_map, List.length_finRange]
  refine ⟨labels.flatMap row, ?_, ?_, size labels⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ (nodup_fin n)
      intro s t ne eq
      exact ne (congrArg Prod.snd (inj eq))
    · refine List.Pairwise.imp ?_ nd
      intro i j ne x hx y hy eq
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst (inj eq))
  · intro x
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨(decode A n (i,t)).property, (spec (i,t)).mpr (List.mem_filter.mp hi).2⟩
    · rintro ⟨least, hx⟩
      obtain ⟨⟨i, t⟩, eq⟩ := decode_surjective A n ⟨x, least⟩
      have he : (decode A n (i,t)).val = x := congrArg Subtype.val eq
      have hkeep := (spec (i,t)).mp (by rwa [he])
      exact ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, hkeep⟩,
        List.mem_map.mpr ⟨t, List.mem_finRange _, he⟩⟩

/-- Least periods make the successive lists disjoint. -/
private theorem sum_periods (P : Point A → Prop) (f : Nat → Nat)
    (parts : ∀ n, HasCount (fun x => Least x n ∧ P x) (f n)) (N : Nat) :
    HasCount (fun x => ∃ n, n < N ∧ Least x n ∧ P x) (Periodic.sumFirst f N) := by
  induction N with
  | zero =>
    exact ⟨[], by simp, fun x => by simp, rfl⟩
  | succ N ih =>
    obtain ⟨xs, nx, mx, lx⟩ := ih
    obtain ⟨ys, ny, my, ly⟩ := parts N
    refine ⟨xs ++ ys, List.nodup_append.mpr ⟨nx, ny, ?_⟩, ?_, ?_⟩
    · intro x hx y hy eq
      subst y
      obtain ⟨n, lt, hn, _⟩ := (mx x).mp hx
      exact ((my x).mp hy).1.2.2 n hn.1 lt hn.2.1
    · intro x
      rw [List.mem_append, mx, my]
      constructor
      · rintro (⟨n, lt, h⟩ | h)
        · exact ⟨n, by omega, h⟩
        · exact ⟨N, by omega, h⟩
      · rintro ⟨n, lt, h⟩
        by_cases eq : n = N
        · subst n
          exact .inr h
        · exact .inl ⟨n, by omega, h⟩
    · rw [List.length_append, lx, ly, Periodic.sumFirst]

/-- Count a property of points by a Boolean criterion on orbit labels.
Only the points satisfying P need a common bound for their least period. -/
theorem by_period (P : Point A → Prop) (N : Nat)
    (bounded : ∀ x, P x → ∃ n, 0 < n ∧ n ≤ N ∧ Least x n)
    (keep : ∀ n, 0 < n → (Fin (count A n) → Bool))
    (spec : ∀ n (hn : 0 < n) (p : Index A n),
      P (decode A n p).val ↔ keep n hn p.1 = true) :
    HasCount P (Periodic.sumFirst (fun n => if hn : 0 < n then
      n * ((List.finRange (count A n)).filter (keep n hn)).length else 0) (N+1)) := by
  let f (n : Nat) := if hn : 0 < n then
    n * ((List.finRange (count A n)).filter (keep n hn)).length else 0
  have parts (n : Nat) : HasCount (fun x => Least x n ∧ P x) (f n) := by
    by_cases hn : 0 < n
    · unfold f
      rw [dif_pos hn]
      exact one_period P n (keep n hn) (spec n hn)
    · unfold f
      rw [dif_neg hn]
      exact ⟨[], by simp, fun x => by simp [Least, hn], rfl⟩
  obtain ⟨xs, nd, mem, size⟩ := sum_periods P f parts (N+1)
  refine ⟨xs, nd, fun x => ?_, size⟩
  rw [mem]
  constructor
  · rintro ⟨_, _, _, hx⟩
    exact hx
  · intro hx
    obtain ⟨n, _, hn, least⟩ := bounded x hx
    exact ⟨n, by omega, least, hx⟩

end SFTDimension.ExchangeList

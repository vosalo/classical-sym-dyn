import Std

/-!
Interpolating a finite family of integer transfers between two large
nonnegative arrays. The safety margin is independent of the number of
uses of each transfer. Neither the array index nor the transfer index
needs a finiteness assumption.
-/

namespace SFTDimension.BridgeLine

variable {α β : Type}

private def total (v : β → α → Int) (L : List β) (c : β → Int) (j : α) : Int :=
  (L.map fun i => c i * v i j).sum

private theorem total_cons (v : β → α → Int) (i : β) (L : List β)
    (c : β → Int) (j : α) :
    total v (i :: L) c j = c i * v i j + total v L c j := by
  simp only [total,List.map_cons,List.sum_cons]

private theorem total_zero (v : β → α → Int) (L : List β) (j : α) :
    total v L (fun _ => 0) j = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [total_cons,Int.zero_mul,Int.zero_add,ih]

private theorem total_sub (v : β → α → Int) (L : List β) (p q : β → Int) (j : α) :
    total v L (fun i => q i - p i) j = total v L q j - total v L p j := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [total_cons,total_cons,total_cons,Int.sub_mul,ih]
    omega

private def rounded (c : β → Nat) (n t : Int) (i : β) : Int := (t * c i) / n

private theorem increment {n t a : Int} (hn : 0 < n) (ha : 0 ≤ a) (hb : a ≤ n) :
    ((t+1) * a) / n - (t * a) / n = 0 ∨ ((t+1) * a) / n - (t * a) / n = 1 := by
  rw [Int.add_mul,Int.one_mul]
  have bounds (z : Int) : n * (z / n) ≤ z ∧ z < n * (z / n) + n := by
    have := Int.emod_nonneg z (by omega : n ≠ 0)
    have := Int.emod_lt_of_pos z hn
    have := Int.mul_ediv_add_emod z n
    omega
  have h := bounds (t*a)
  have k := bounds (t*a+a)
  have lo : (t*a) / n ≤ (t*a+a) / n := by
    apply Int.le_of_not_gt
    intro bad
    have m := Int.mul_le_mul_of_nonneg_left (show (t*a+a) / n + 1 ≤ (t*a) / n by omega) (Int.le_of_lt hn)
    rw [Int.mul_add,Int.mul_one] at m
    omega
  have hi : (t*a+a) / n ≤ (t*a) / n + 1 := by
    apply Int.le_of_not_gt
    intro bad
    have m := Int.mul_le_mul_of_nonneg_left (show (t*a) / n + 1 + 1 ≤ (t*a+a) / n by omega) (Int.le_of_lt hn)
    rw [Int.mul_add,Int.mul_add,Int.mul_one] at m
    omega
  omega

private theorem error_term {n z b u : Int} (hn : 0 < n) (hb : 0 ≤ b) (hu : u ≤ b) :
    z * u ≤ n * (z / n * u) + n * b := by
  have a := Int.mul_le_mul_of_nonneg_left hu (Int.emod_nonneg z (by omega : n ≠ 0))
  have g := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt (Int.emod_lt_of_pos z hn)) hb
  have h := congrArg (fun w : Int => w * u) (Int.mul_ediv_add_emod z n)
  change (n * (z / n) + z % n) * u = z * u at h
  rw [Int.add_mul,Int.mul_assoc] at h
  omega

private theorem error_total (L : List β) (v : β → α → Int)
    (c : β → Nat) (n t b : Int) (hn : 0 < n) (hb : 0 ≤ b)
    (hv : ∀ i ∈ L, ∀ j, -b ≤ v i j ∧ v i j ≤ b) (j : α) :
    t * total v L (fun i => (c i : Int)) j ≤
      n * total v L (rounded c n t) j + n * ((L.length : Int) * b) := by
  induction L with
  | nil => simp [total]
  | cons i L ih =>
    have e := error_term (z := t*c i) hn hb (hv i (by simp) j).2
    rw [Int.mul_assoc] at e
    have k := ih (fun i h => hv i (List.mem_cons_of_mem _ h))
    rw [total_cons,total_cons,List.length_cons,Int.natCast_succ,
      Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_add,Int.mul_add]
    unfold rounded at *
    omega


/-- Execute one batch, with at most one application per list position. -/
private theorem batch (v : β → α → Int) (b : Int) (hb : 0 ≤ b)
    (R : (α → Int) → (α → Int) → Prop)
    (refl : ∀ X, R X X) (trans : ∀ X Y Z, R X Y → R Y Z → R X Z)
    (L : List β) (d : β → Int)
    (step : ∀ X i, i ∈ L → (∀ j, b ≤ X j) → R X (fun j => X j + v i j))
    (hv : ∀ i ∈ L, ∀ j, -b ≤ v i j ∧ v i j ≤ b)
    (hd : ∀ i ∈ L, d i = 0 ∨ d i = 1)
    (X : α → Int) (hx : ∀ j, b + (L.length : Int) * b ≤ X j) :
    R X (fun j => X j + total v L d j) := by
  induction L generalizing X with
  | nil => simpa [total] using refl X
  | cons i L ih =>
    let Y := fun j => X j + d i * v i j
    have old (j : α) : b + (L.length : Int) * b + b ≤ X j := by
      have h := hx j
      rw [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul] at h
      omega
    have h₀ : R X Y := by
      rcases hd i (by simp) with e | e
      · simpa [Y,e] using refl X
      · have safe (j) : b ≤ X j := by
          have := old j
          have := Int.mul_nonneg (Int.natCast_nonneg L.length) hb
          omega
        simpa [Y,e] using step X i (by simp) safe
    have h₁ (j : α) : b + (L.length : Int) * b ≤ Y j := by
      have := old j
      have := (hv i (by simp) j).1
      rcases hd i (by simp) with e | e <;> simp only [Y,e,Int.zero_mul,Int.one_mul] <;> omega
    have h₂ := ih (fun X k hk => step X k (List.mem_cons_of_mem _ hk))
      (fun k hk => hv k (List.mem_cons_of_mem _ hk))
      (fun k hk => hd k (List.mem_cons_of_mem _ hk)) Y h₁
    apply trans _ _ _ h₀
    simpa only [Y,total_cons,Int.add_assoc] using h₂


private theorem bound (L : List β) (c : β → Nat) :
    ∃ n : Nat, 0 < n ∧ ∀ i ∈ L, c i ≤ n := by
  induction L with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons i L ih =>
    obtain ⟨n,hn,le⟩ := ih
    refine ⟨n+c i,by omega,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | m
    · omega
    · have := le k m
      omega

/-- At time t, round down the amount of every transfer used on the
straight segment from X to Y.  Rounding costs at most |L| b per entry,
and executing the next batch costs at most another |L| b. -/
theorem interpolate (L : List β) (v : β → α → Int) (b : Int) (hb : 0 ≤ b)
    (hv : ∀ i ∈ L, ∀ j, -b ≤ v i j ∧ v i j ≤ b) :
    ∃ M : Int, ∀ (R : (α → Int) → (α → Int) → Prop),
      (∀ X, R X X) →
      (∀ X Y Z, R X Y → R Y Z → R X Z) →
      (∀ X i, i ∈ L → (∀ j, b ≤ X j) → R X (fun j => X j + v i j)) →
      ∀ (X Y : α → Int) (c : β → Nat),
      (∀ j, M ≤ X j) → (∀ j, M ≤ Y j) →
      (∀ j, Y j = X j + (L.map fun i => (c i : Int) * v i j).sum) → R X Y := by
  let m := (L.length : Int) * b
  refine ⟨b + m + m,?_⟩
  intro R refl trans step X Y c hx hy eq
  obtain ⟨n,hn,le⟩ := bound L c
  have pos : 0 < (n : Int) := by omega
  let stage (t : Nat) := fun j => X j + total v L (rounded c n t) j
  have safe (t : Nat) (ht : t ≤ n) (j : α) : b + m ≤ stage t j := by
    have lowX := Int.mul_le_mul_of_nonneg_left (hx j) (show (0:Int) ≤ n-t by omega)
    have lowY := Int.mul_le_mul_of_nonneg_left (hy j) (Int.natCast_nonneg t)
    have h : Y j = X j + total v L (fun i => (c i : Int)) j := eq j
    rw [Int.sub_mul, Int.sub_mul,Int.mul_add (n:Int) (b+m)] at lowX
    rw [h,Int.mul_add (t:Int) (X j)] at lowY
    have er := error_total L v c n t b pos hb hv j
    apply Int.le_of_mul_le_mul_left _ pos
    dsimp only [stage]
    rw [Int.mul_add (n:Int) (X j)]
    unfold m at *
    omega
  have path (t : Nat) (ht : t ≤ n) : R X (stage t) := by
    induction t with
    | zero =>
      have e : rounded c n 0 = fun _ => 0 := by funext i; simp [rounded]
      simpa only [stage,Int.natCast_zero,e,total_zero,Int.add_zero] using refl X
    | succ t ih =>
      let d (i : β) := rounded c n (↑(t+1)) i - rounded c n t i
      have hd (i : β) (hi : i ∈ L) : d i = 0 ∨ d i = 1 := by
        have := le i hi
        unfold d rounded
        rw [Int.natCast_succ]
        exact increment pos (Int.natCast_nonneg _) (by omega)
      have next := batch v b hb R refl trans L d step hv hd (stage t) (safe t (by omega))
      have e : (fun j => stage t j + total v L d j) = stage (t+1) := by
        funext j
        dsimp only [stage,d]
        rw [total_sub]
        omega
      rw [e] at next
      exact trans _ _ _ (ih (by omega)) next
  have last : stage n = Y := by
    have e : rounded c n n = fun i => (c i : Int) := by
      funext i
      exact Int.mul_ediv_cancel_left _ (by omega)
    funext j
    unfold stage
    rw [e]
    exact (eq j).symm
  rw [← last]
  exact path n (Nat.le_refl _)

end SFTDimension.BridgeLine


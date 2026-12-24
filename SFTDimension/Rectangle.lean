import Std
/-!
Positive scheduling for rectangular signed row moves on subdivided graphs.
An edge type (u,v,k) means a path of length k+1 with private interior.
The mathematical statement is about edge counts and legal expansions.
It does not identify their actions on the topological shift.
-/
namespace SFTDimension.Rectangle
variable {d : Nat}

structure Edge (d : Nat) where
  src : Fin d
  dst : Fin d
  extra : Nat
  deriving DecidableEq

abbrev Counts (d : Nat) := Edge d → Int
def Good (A : Counts d) := ∀ j, 0 ≤ A j

/-- Concatenations with every successor of a chosen edge. -/
def produce (A : Counts d) (i j : Edge d) : Int :=
  if i.src = j.src ∧ i.extra < j.extra then
    A ⟨i.dst,j.dst,j.extra-i.extra-1⟩
  else 0

def change (A : Counts d) (i j : Edge d) : Int :=
  produce A i j - (if i = j then 1 else 0)

def sum (A : Counts d) : List (Edge d) → Edge d → Int
  | [],_ => 0
  | i::l,j => change A i j + sum A l j

/-- A legal path includes every intermediate nonnegative count table.
The slope of a step is calculated from the CURRENT graph. -/
inductive Expands : Counts d → Counts d → Prop where
  | done {A} (h : Good A) : Expands A A
  | step {A Z} (i : Edge d) (ok : Good A) (nonloop : i.src ≠ i.dst) (has : 0 < A i)
      (rest : Expands (fun j => A j + change A i j) Z) : Expands A Z

def Rect (L : List (Edge d)) := ∀ i ∈ L, ∀ j ∈ L, i.src ≠ j.dst

theorem untouched (A : Counts d) (i j : Edge d) (h : i.src ≠ j.src) :
    change A i j = 0 := by
  have hn : i ≠ j := fun e => h (congrArg Edge.src e)
  simp [change, produce, hn, h]

theorem untouched_sum (A : Counts d) (L : List (Edge d)) (j : Edge d)
    (h : ∀ i ∈ L, i.src ≠ j.src) : sum A L j = 0 := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [sum,untouched _ _ _ (h i (by simp)), ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
    rfl

theorem not_consumed {A : Counts d} (ha : Good A) (L : List (Edge d)) (j : Edge d)
    (h : j ∉ L) : 0 ≤ sum A L j := by
  induction L with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    have hn : i ≠ j := fun e => h (by simp [e])
    have hg : 0 ≤ produce A i j := by unfold produce; split; apply ha; omega
    rw [sum,change,if_neg hn]
    exact Int.add_nonneg (by omega) (ih (fun h' => h (List.mem_cons_of_mem i h')))

theorem no_supply (A : Counts d) (L : List (Edge d)) (j : Edge d)
    (h : ∀ i ∈ L, j.extra ≤ i.extra) : sum A L j ≤ 0 := by
  induction L with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih (fun x hx => h _ (List.mem_cons_of_mem i hx))
    rw [sum,change,produce,if_neg (by omega)]
    split <;> omega

theorem perm_sum (A : Counts d) {L L' : List (Edge d)} (h : L.Perm L') (j) :
    sum A L j = sum A L' j := by
  induction h with
  | nil => rfl
  | cons i h ih => rw [sum,sum,ih]
  | swap => simp only [sum]; omega
  | trans p q hp hq => exact hp.trans hq

/-- Increasing degree means that when the first move is due, nothing
remaining on the list can supply a missing edge of that length. -/
theorem scheduled {A B Z : Counts d} (hb : Good B) (hz : Good Z)
    (L : List (Edge d)) (rect : Rect L)
    (sorted : L.Pairwise (fun i j => i.extra ≤ j.extra))
    (fixedRows : ∀ i ∈ L, ∀ j : Edge d, i.dst = j.src → B j = A j)
    (endpt : ∀ j, Z j = B j + sum A L j) : Expands B Z := by
  induction L generalizing B with
  | nil =>
    have he : Z = B := funext (fun j => by simpa [sum] using endpt j)
    rw [he]; exact .done hb
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp sorted
    have ne := rect i (by simp) i (by simp)
    have same (j) : change B i j = change A i j := by
      unfold change produce
      split <;> simp [fixedRows i (by simp)]
    have has : 0 < B i := by
      have hh := no_supply A l i hi
      have e := endpt i
      have g := hz i
      simp only [sum, change, produce, Nat.lt_irrefl, and_false, if_false, if_true] at e
      omega
    apply Expands.step i hb ne has
    apply ih
    · intro j
      have hp : 0 ≤ produce B i j := by unfold produce; split; apply hb; omega
      simp only [change]
      split
      · subst j; omega
      · have := hb j; omega
    · exact fun p hp q hq => rect p (by simp [hp]) q (by simp [hq])
    · exact hl
    · intro p hp j hj
      have he := rect i (by simp) p (by simp [hp])
      rw [untouched _ _ _ (by rw [← hj]; exact he),Int.add_zero]
      exact fixedRows p (by simp [hp]) _ hj
    · intro j
      rw [endpt,sum,same,Int.add_assoc]

theorem schedule {A B Z : Counts d} (hb : Good B) (hz : Good Z)
    (L : List (Edge d)) (rect : Rect L)
    (fixedRows : ∀ i ∈ L, ∀ j : Edge d, i.dst = j.src → B j = A j)
    (endpt : ∀ j, Z j = B j + sum A L j) : Expands B Z := by
  let le := fun i j : Edge d => decide (i.extra ≤ j.extra)
  have trans : ∀ i j k, le i j → le j k → le i k := by
    simp only [le,decide_eq_true_eq]; intros; omega
  have total : ∀ i j, le i j || le j i := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]; intros; omega
  apply scheduled (A := A) hb hz (L.mergeSort le)
  · intro i hi j hj
    exact rect i (List.mem_mergeSort.mp hi) j (List.mem_mergeSort.mp hj)
  · simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort trans total L
  · intro i hi
    exact fixedRows i (List.mem_mergeSort.mp hi)
  · intro j
    rw [perm_sum A (List.mergeSort_perm L le),endpt]

/-- If B is obtained from A by a signed rectangular combination of
row increments, admissibility of A and B suffices. P and N record
the positive and negative parts, repeated with multiplicity. -/
theorem signed_rectangle {A B : Counts d} (ha : Good A) (hb : Good B)
    (P N : List (Edge d)) (rect : Rect (P ++ N))
    (disjoint : ∀ i ∈ P, i ∉ N)
    (algebra : ∀ j, B j = A j + sum A P j - sum A N j) :
    ∃ Z, Good Z ∧ Expands A Z ∧ Expands B Z := by
  let Z := fun j => A j + sum A P j
  have eq (j) : Z j = B j + sum A N j := by rw [algebra,Int.sub_add_cancel]
  have hz : Good Z := by
    intro j
    by_cases h : j ∈ P
    · rw [eq]; exact Int.add_nonneg (hb _) (not_consumed ha N j (disjoint j h))
    · exact Int.add_nonneg (ha _) (not_consumed ha P j h)
  refine ⟨Z,hz,?_,?_⟩
  · apply schedule (A := A) ha hz P _ (fun _ _ _ _ => rfl) (fun _ => rfl)
    exact fun i hi j hj => rect i (by simp [hi]) j (by simp [hj])
  · apply schedule (A := A) hb hz N _ _ eq
    · exact fun i hi j hj => rect i (by simp [hi]) j (by simp [hj])
    · intro i hi j hj
      have neq (k) (hk : k ∈ P ++ N) : k.src ≠ j.src := by
        rw [← hj]; exact rect k hk i (by simp [hi])
      rw [algebra,untouched_sum A P j (fun k hk => neq k (by simp [hk])),
          untouched_sum A N j (fun k hk => neq k (by simp [hk]))]
      simp

end SFTDimension.Rectangle

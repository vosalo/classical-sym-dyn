import Std

/-! Exact signed interpolation with difference constraints on the sparse cells.
Variables are the cumulative transfers. An increment must have one token on
every incoming edge, even a loop. A decrement needs one on every outgoing
edge. A strictly feasible scaled potential gives a tie breaker for tight edges.
The other cells are arbitrary linear forms with a uniform safety margin. -/
namespace SFTDimension.PhaseTube
variable {α β : Type}

def Feasible (E : β → β → Prop) (w : β → β → Int) (f : β → Int) : Prop :=
  ∀ i j, E i j → f j ≤ w i j + f i

def Strict (E : β → β → Prop) (w : β → β → Int) : Prop :=
  ∃ (N : Int) (q : β → Int), 0 < N ∧ ∀ i j, E i j → q j < N * w i j + q i

def SumAt (L : List β) (v : β → α → Int) (f : β → Int) (a : α) : Int :=
  (L.map fun i => f i * v i a).sum

def Clear (L : List β) (v : β → α → Int) (b : Int) (z : α → Int) (f : β → Int) :=
  ∀ a, b ≤ z a + SumAt L v f a

def Fire (E : β → β → Prop) (w : β → β → Int) (f : β → Int) (i : β) (d : Int) :=
  (d = 1 ∧ ∀ j, E j i → f i < w j i + f j) ∨
  (d = -1 ∧ ∀ j, E i j → f j < w i j + f i)

def change [DecidableEq β] (f : β → Int) (i : β) (d : Int) (j : β) :=
  if j = i then f j + d else f j

variable {E : β → β → Prop} {w : β → β → Int} {L : List β}
  {f g : β → Int}

private theorem pick (A : List β) (p : β → Prop) (u : β → Int)
    (ex : ∃ i ∈ A, p i) : ∃ i, p i ∧ ∀ j ∈ A, p j → u i ≤ u j := by
  induction A with
  | nil => simp at ex
  | cons a A ih =>
    by_cases h : ∃ i ∈ A, p i
    · obtain ⟨i,hi,m⟩ := ih h
      by_cases k : p a ∧ u a < u i
      · refine ⟨a,k.1,fun j hj hj' => ?_⟩
        rcases List.mem_cons.mp hj with rfl|e
        · exact Int.le_refl _
        · exact Int.le_trans (Int.le_of_lt k.2) (m j e hj')
      refine ⟨i,hi,fun j hj hj' => ?_⟩
      rcases List.mem_cons.mp hj with rfl|e
      · exact Int.le_of_not_gt fun t=>k ⟨hj',t⟩
      exact m j e hj'
    · obtain ⟨i,hi,k⟩ := ex
      rcases List.mem_cons.mp hi with rfl|e
      · refine ⟨i,k,fun j hj hj' => ?_⟩
        rcases List.mem_cons.mp hj with rfl|e
        · exact Int.le_refl _
        · exact False.elim (h ⟨_,e,hj'⟩)
      exact False.elim (h ⟨_,e,k⟩)

theorem available (all : ∀ i, i ∈ L) (s : Strict E w)
    (hf : Feasible E w f) (hg : Feasible E w g) (ne : f ≠ g) :
    ∃ i d, Fire E w f i d ∧ ((d = 1 ∧ f i < g i) ∨ (d = -1 ∧ g i < f i)) := by
  obtain ⟨N,q,_,strict⟩ := s
  let u := fun i => N * f i - q i
  have tight (i j) (e : E i j) (t : f j = w i j + f i) : u i < u j := by
    have := strict i j e
    unfold u
    rw [t,Int.mul_add]
    omega
  by_cases a : ∃ i ∈ L, f i < g i
  · obtain ⟨i,h,m⟩ := pick L _ u a
    refine ⟨i,1,Or.inl ⟨rfl,fun j e => ?_⟩,Or.inl ⟨rfl,h⟩⟩
    apply Int.lt_of_not_ge
    intro k
    have t := tight j i e (Int.le_antisymm (hf j i e) k)
    have := hg j i e
    exact Int.not_le.mpr t (m j (all j) (by omega))
  have b : ∃ i ∈ L, g i < f i := by
    apply Classical.byContradiction
    intro no
    apply ne
    funext i
    have h : ¬ f i < g i := fun e => a ⟨i,all i,e⟩
    have k : ¬ g i < f i := fun e => no ⟨i,all i,e⟩
    omega
  obtain ⟨i,h,m⟩ := pick L _ (fun i => -u i) b
  refine ⟨i,-1,Or.inr ⟨rfl,fun j e => ?_⟩,Or.inr ⟨rfl,h⟩⟩
  apply Int.lt_of_not_ge
  intro k
  have t := tight i j e (Int.le_antisymm (hf i j e) k)
  have := hg i j e
  have l := m j (all j) (by omega)
  omega

section
variable [DecidableEq β]

theorem Fire.legal {i : β} {d : Int} (a : Fire E w f i d) (hf : Feasible E w f) :
    Feasible E w (change f i d) := by
  intro x y e
  have := hf x y e
  unfold change
  rcases a with ⟨rfl,k⟩|⟨rfl,k⟩
  · by_cases h : y = i
    · subst y; have := k x e; split <;> split <;> omega
    · simp only [if_neg h]; split <;> omega
  · by_cases h : x = i
    · subst x; have := k y e; split <;> simp only <;> omega
    · simp only [if_neg h]; split <;> omega

private def count (g f : β → Int) (L : List β) : Nat :=
  (L.map fun i => (g i - f i).natAbs).sum

private theorem drop {i : β} {d : Int}
    (a : (d = 1 ∧ f i < g i) ∨ (d = -1 ∧ g i < f i)) :
    count g (change f i d) L ≤ count g f L ∧
      (i ∈ L → count g (change f i d) L < count g f L) := by
  unfold count
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons] at *
    by_cases e : x = i
    · subst x; rw [show change f i d i = f i + d by simp [change]]; omega
    · rw [show change f i d x = f x by simp [change,e]]; rw [or_iff_right (Ne.symm e)]; constructor; · omega
      intro h; have := ih.2 h; omega

def Between (a g f : β → Int) :=
  ∀ i, (a i ≤ f i ∧ f i ≤ g i) ∨ (g i ≤ f i ∧ f i ≤ a i)

theorem batch {f : β → Int} (all : ∀ i, i ∈ L) (s : Strict E w) (a : β → Int)
    (R : (β → Int) → (β → Int) → Prop)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (step : ∀ x i d, Between a g x → Feasible E w x → Fire E w x i d → R x (change x i d))
    (hf : Feasible E w f) (hg : Feasible E w g) (mid : Between a g f) : R f g := by
  by_cases e : f = g
  · exact e ▸ refl f
  obtain ⟨i,d,k,t⟩ := available all s hf hg e
  have less := (drop t).2 (all i)
  apply trans f _ g (step f i d mid hf k)
  apply batch all s a R refl trans step (k.legal hf) hg
  intro j
  have := mid j
  unfold change
  split
  · next eq => subst j; omega
  · exact this
termination_by count g f L
end

def stage (g : β → Int) (n t : Int) (i : β) := t * g i / n

private theorem floor_bounds (n z : Int) (hn : 0 < n) :
    n * (z / n) ≤ z ∧ z < n * (z / n) + n := by
  have := Int.emod_nonneg z (by omega : n ≠ 0)
  have := Int.emod_lt_of_pos z hn
  have := Int.mul_ediv_add_emod z n
  omega

theorem floor_feasible {n t : Int} (hn : 0 < n) (t0 : 0 ≤ t) (tn : t ≤ n)
    (hw : ∀ i j, E i j → 0 ≤ w i j) (hg : Feasible E w g) :
    Feasible E w (stage g n t) := by
  intro i j e
  have low := Int.mul_le_mul_of_nonneg_left (hg i j e) t0
  rw [Int.mul_add] at low
  have high := Int.mul_le_mul_of_nonneg_right tn (hw i j e)
  have l := floor_bounds n (t*g i) hn
  have r := floor_bounds n (t*g j) hn
  unfold stage
  apply Int.le_of_not_gt
  intro bad
  have m := Int.mul_le_mul_of_nonneg_left
    (show w i j + t*g i/n + 1 ≤ t*g j/n by omega) (Int.le_of_lt hn)
  rw [Int.mul_add,Int.mul_add,Int.mul_one] at m
  omega

private theorem error {n t : Int} (hn : 0 < n)
    (h : Between (stage g n t) (stage g n (t+1)) f)
    (i : β) (hi : -n ≤ g i ∧ g i ≤ n) :
    -(n+n) ≤ t*g i - n*f i ∧ t*g i - n*f i ≤ n+n := by
  have l := floor_bounds n (t*g i) hn
  have k := floor_bounds n ((t+1)*g i) hn
  rw [Int.add_mul,Int.one_mul] at k
  have a := h i
  simp only [stage,Int.add_mul,Int.one_mul] at a
  rcases a with ⟨x,y⟩|⟨x,y⟩ <;>
    have := Int.mul_le_mul_of_nonneg_left x (Int.le_of_lt hn) <;>
    have := Int.mul_le_mul_of_nonneg_left y (Int.le_of_lt hn) <;> omega

private theorem tube {n t b : Int} (hn : 0 < n)
    (h : Between (stage g n t) (stage g n (t+1)) f)
    (bound : ∀ i ∈ L, -n ≤ g i ∧ g i ≤ n) (v : β → α → Int)
    (hv : ∀ i ∈ L, ∀ a, -b ≤ v i a ∧ v i a ≤ b) (a : α) :
    t * SumAt L v g a ≤ n * (SumAt L v f a + (L.length : Int) * (b+b)) := by
  induction L with
  | nil => simp [SumAt]
  | cons i l ih =>
    have u := ih (fun j e => bound j (by simp [e])) (fun j e => hv j (by simp [e]))
    have he := error hn h i (bound i (by simp))
    have ka := hv i (by simp) a
    have e : (t*g i - n*f i) * v i a ≤ (n+n)*b := by
      by_cases pos : 0 ≤ v i a
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right he.2 pos)
          (Int.mul_le_mul_of_nonneg_left ka.2 (by omega))
      · have m := Int.mul_le_mul_of_nonneg_right he.1 (show 0 ≤ -v i a by omega)
        have y := Int.mul_le_mul_of_nonneg_left ka.1 (show 0 ≤ n+n by omega)
        rw [Int.neg_mul, Int.mul_neg, Int.mul_neg] at m
        rw [Int.mul_neg] at y
        omega
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.add_mul] at e
    simp only [SumAt,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.add_mul,Int.one_mul,Int.mul_add] at u ⊢
    omega

private theorem cap (g : β → Int) (L : List β) :
    ∃ n : Nat, 0 < n ∧ ∀ i ∈ L, -(n : Int) ≤ g i ∧ g i ≤ (n : Int) := by
  induction L with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons i l ih =>
    obtain ⟨n,hn,h⟩ := ih
    refine ⟨n+(g i).natAbs,by omega,?_⟩
    intro j e
    rcases List.mem_cons.mp e with rfl|a
    · omega
    · have := h j a; omega

/-- All variables may move in either direction. The final cumulative vector
is exactly g even if its net effect on every cell is zero. -/
theorem interpolate [DecidableEq β] (all : ∀ i, i ∈ L) (s : Strict E w)
    (hw : ∀ i j, E i j → 0 ≤ w i j) (hg : Feasible E w g)
    (v : β → α → Int) (b : Int)
    (hv : ∀ i ∈ L, ∀ a, -b ≤ v i a ∧ v i a ≤ b) (z : α → Int)
    (start : ∀ a, b + (L.length : Int)*(b+b) ≤ z a)
    (finish : ∀ a, b + (L.length : Int)*(b+b) ≤ z a + SumAt L v g a)
    (R : (β → Int) → (β → Int) → Prop)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (step : ∀ x i d, Clear L v b z x → Feasible E w x → Fire E w x i d →
      R x (change x i d)) : R (fun _ => 0) g := by
  obtain ⟨n,hpos,bound⟩ := cap g L
  have hn : 0 < (n : Int) := by omega
  have path (t : Nat) (ht : t ≤ n) : R (fun _ => 0) (stage g n t) := by
    induction t with
    | zero =>
      have e : stage g n 0 = fun _ => 0 := by funext i; simp [stage]
      rw [Int.natCast_zero,e]
      exact refl _
    | succ t ih =>
      rw [Int.natCast_succ]
      apply trans _ _ _ (ih (by omega))
      apply batch all s (stage g n t) R refl trans
      · intro x i d mid hf ok
        apply step x i d _ hf ok
        intro a
        have lo := Int.mul_le_mul_of_nonneg_left (start a) (show (0:Int) ≤ n-t by omega)
        have hi := Int.mul_le_mul_of_nonneg_left (finish a) (Int.natCast_nonneg t)
        have te := tube hn mid bound v hv a
        rw [Int.sub_mul, Int.sub_mul] at lo
        rw [Int.mul_add (t:Int) (z a)] at hi
        rw [Int.mul_add] at te
        apply Int.le_of_mul_le_mul_left _ hn
        rw [Int.mul_add (n:Int) b] at lo
        rw [Int.mul_add (n:Int) (z a)]
        omega
      · exact floor_feasible hn (by omega) (by omega) hw hg
      · exact floor_feasible hn (by omega) (by omega) hw hg
      · exact fun _ => by omega
  have last : stage g n n = g := by
    funext i
    exact Int.mul_ediv_cancel_left _ (by omega)
  simpa only [last] using path n (Nat.le_refl _)

/-- For nonnegative weights one only needs a bounded length of walks
consisting entirely of zero edges. This includes directed cycles with
one or more tokens. -/
inductive EmptyWalk (E : β → β → Prop) (w : β → β → Int) : β → Nat → Prop
  | start (j : β) : EmptyWalk E w j 0
  | extend {i j : β} {m : Nat} : EmptyWalk E w i m → E i j → w i j = 0 →
      EmptyWalk E w j (m+1)

private theorem largest (p : Nat → Prop) (n : Nat) (h : p 0) :
    ∃ k, k ≤ n ∧ p k ∧ ∀ j, j ≤ n → p j → j ≤ k := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,h,fun _ e _ => e⟩
  | succ n ih =>
    by_cases b : p (n+1)
    · exact ⟨n+1,Nat.le_refl _,b,fun _ e _ => e⟩
    obtain ⟨k,hk,hp,m⟩ := ih
    refine ⟨k,by omega,hp,fun j e a => m j ?_ a⟩
    have ne : j ≠ n+1 := fun z => b (z ▸ a)
    omega

theorem strict_of_bounded (hw : ∀ i j, E i j → 0 ≤ w i j) (n : Nat)
    (bound : ∀ i m, EmptyWalk E w i m → m ≤ n) : Strict E w := by
  have ex (i) := largest (EmptyWalk E w i) n (.start i)
  let r (i) := Classical.choose (ex i)
  have spec (i) : r i ≤ n ∧ EmptyWalk E w i (r i) ∧
      ∀ j, j ≤ n → EmptyWalk E w i j → j ≤ r i := Classical.choose_spec (ex i)
  refine ⟨(n:Int)+1,fun i => -(r i : Int),by omega,?_⟩
  intro i j e
  dsimp only
  by_cases a : w i j = 0
  · have u := EmptyWalk.extend (spec i).2.1 e a
    have := (spec j).2.2 _ (bound _ _ u) u
    rw [a,Int.mul_zero]; omega
  · have h := hw _ _ e
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w i j by omega)
      (show 0 ≤ (n:Int)+1 by omega)
    rw [Int.mul_one] at this
    have := (spec i).1
    omega

#print axioms interpolate
#print axioms strict_of_bounded
end SFTDimension.PhaseTube

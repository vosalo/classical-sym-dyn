import SFTDimension.Orbit

/-!
Multiplicativity of the sign used by the labelled periodic system.
Tracking two inversion counts together lets us reorder the input list.
-/
namespace SFTDimension.Periodic

/-- Count a pair when the earlier entry has smaller image. Evaluating
this on the descending list m-1, …, 0 gives the usual inversion count. -/
private def pairs (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: l => pairs f l + l.countP (fun y => decide (f x < f y))

private theorem larger_eq (f : Nat → Nat) (y k : Nat) :
    (List.range k).countP (fun i => decide (y < f i)) = larger f y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ,List.countP_append,ih,List.countP_singleton,larger,
      decide_eq_true_iff]

private theorem pairs_eq (f : Nat → Nat) (k : Nat) :
    pairs f (List.range k).reverse = inversions f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.reverse_append]
    change pairs f (k :: (List.range k).reverse) = _
    rw [pairs,ih,List.countP_reverse,larger_eq,inversions]

private theorem pairs_map (f g : Nat → Nat) (l : List Nat) :
    pairs f (l.map g) = pairs (f ∘ g) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,pairs,ih,List.countP_map,pairs]
    rfl

/-- Swapping two distinct neighbours changes both counts by one in
absolute value. Thus their sum has invariant parity. -/
private theorem pairs_perm {l l' : List Nat} (h : l.Perm l')
    (f : Nat → Nat) (inj : Function.Injective f) :
    (pairs f l + pairs id l) % 2 = (pairs f l' + pairs id l') % 2 := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [pairs,h.countP_eq]
    omega
  | swap x y l =>
    by_cases e : x = y
    · subst y
      rfl
    have ne : f x ≠ f y := fun eq => e (inj eq)
    simp only [pairs,List.countP_cons,decide_eq_true_iff,id_eq]
    (repeat' split) <;> omega
  | trans _ _ ih jh => exact ih.trans jh

variable {m : Nat}

/-- Extend a finite permutation by the identity outside its range. -/
private def push (p : Perm (Fin m)) : Nat → Nat := extend (fun i => (p.act i).val)

private theorem push_left (p : Perm (Fin m)) (i : Nat) :
    push (reverse p) (push p i) = i := by
  by_cases h : i < m
  · simp [push,extend,h,reverse,p.left]
  · simp [push,extend,h]

private theorem push_inj (p : Perm (Fin m)) : Function.Injective (push p) := by
  intro i j e
  rw [← push_left p i,← push_left p j,e]

private theorem push_lt (p : Perm (Fin m)) (i : Nat) : push p i < m ↔ i < m := by
  by_cases h : i < m <;> simp [push,extend,h]

private theorem push_perm (p : Perm (Fin m)) :
    ((List.range m).reverse.map (push p)).Perm (List.range m).reverse := by
  apply List.perm_iff_count.mpr
  intro i
  have inv (j : Nat) : push p j = i ↔ j = push (reverse p) i := by
    constructor
    · intro h
      rw [← h,push_left]
    · intro h
      rw [h]
      exact push_left (reverse p) i
  have e : ((List.range m).reverse.map (push p)).count i =
      (List.range m).reverse.count (push (reverse p) i) := by
    rw [List.count_eq_countP,List.countP_map,List.count_eq_countP]
    apply List.countP_congr
    intro j _
    simp [inv]
  simp only [e,List.count_reverse,List.count_range,push_lt]

private theorem push_comp (p q : Perm (Fin m)) :
    push q ∘ push p = extend (fun i => (q.act (p.act i)).val) := by
  funext i
  by_cases h : i < m <;> simp [push,extend,h]

/-- Composing permutations adds the inversion parities modulo two. -/
theorem oddSign_comp (p q : Perm (Fin m)) :
    oddSign (fun i => q.act (p.act i)) = (oddSign p.act ^^ oddSign q.act) := by
  have e := pairs_perm (push_perm p) (push q) (push_inj q)
  rw [pairs_map,pairs_map,Function.id_comp,pairs_eq,pairs_eq,pairs_eq,pairs_eq,
    inversions_id,Nat.add_zero] at e
  unfold oddSign
  rw [← push_comp p q]
  change decide (inversions (push q ∘ push p) m % 2 = 1) =
    (decide (inversions (push p) m % 2 = 1) ^^ decide (inversions (push q) m % 2 = 1))
  by_cases h : inversions (push p) m % 2 = 1 <;>
    by_cases g : inversions (push q) m % 2 = 1 <;> simp [h,g] <;> omega

end SFTDimension.Periodic

import SFTDimension.PositiveSupply

/-!
# Signed weighted coefficients to admissible expansion schedules

A coefficient of degree k+1 is stored at extra = k. For a finite signed
rectangle Y the coefficient of M' in I−M' = (I+Y)(I−M) is calculated
by summing Yᵢ times the concatenation contribution minus the direct edge.
No expansion order or choice of positive and negative lists is required.
-/
namespace SFTDimension.Rectangle.Positive.Coeff
open SFTDimension.Supply
variable {d n w : Nat} {A B Y : Counts d} {s : Fin d}

def keys (d n : Nat) : List (Edge d) :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    (List.range n).map (fun k => ⟨i,j,k⟩)

theorem mem_keys (i : Edge d) : i ∈ keys d n ↔ i.extra < n := by
  obtain ⟨a,b,c⟩ := i
  simp [keys,Edge.mk.injEq]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩; exact h
  · exact fun h => ⟨a,b,c,h,rfl,rfl,rfl⟩

def copies (Y : Counts d) (l : List (Edge d)) :=
  l.flatMap fun i => List.replicate (Y i).toNat i

def minus (Y : Counts d) : Counts d := fun i => -Y i

theorem mem_copies (Y : Counts d) (l : List (Edge d)) (i : Edge d) :
    i ∈ copies Y l ↔ i ∈ l ∧ 0 < Y i := by
  simp only [copies,List.mem_flatMap,List.mem_replicate]
  constructor
  · rintro ⟨j,h,m,rfl⟩
    exact ⟨h,by omega⟩
  · rintro ⟨h,p⟩
    exact ⟨i,h,by omega,rfl⟩

private theorem repeated (A : Counts d) (i j : Edge d) (m : Nat) :
    sum A (List.replicate m i) j = (m:Int) * change A i j := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [List.replicate_succ,sum,ih,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

def weighted (A Y : Counts d) (l : List (Edge d)) (j : Edge d) : Int :=
  (l.map (fun i => Y i * change A i j)).sum

theorem weighted_eq (A Y : Counts d) (l : List (Edge d)) (j : Edge d) :
    weighted A Y l j = sum A (copies Y l) j - sum A (copies (minus Y) l) j := by
  induction l with
  | nil => simp [weighted,copies,sum]
  | cons i l ih =>
    have t : Y i = ((Y i).toNat : Int) - ((minus Y i).toNat : Int) := by
      unfold minus; omega
    change Y i * change A i j + weighted A Y l j =
      sum A (List.replicate (Y i).toNat i ++ copies Y l) j -
      sum A (List.replicate (minus Y i).toNat i ++ copies (minus Y) l) j
    have eq := congrArg (fun z : Int => z * change A i j) t
    dsimp only at eq
    rw [Int.sub_mul] at eq
    rw [sum_append,sum_append,repeated,repeated,ih,eq]
    omega

def SignedRect (Y : Counts d) : Prop :=
  ∀ i j, Y i ≠ 0 → Y j ≠ 0 → i.src ≠ j.dst

def Apply (A B Y : Counts d) (n : Nat) : Prop :=
  (∀ i, n ≤ i.extra → Y i = 0) ∧
  ∀ j, B j = A j + weighted A Y (keys d n) j

def pos (Y : Counts d) (n : Nat) := copies Y (keys d n)
def neg (Y : Counts d) (n : Nat) := copies (minus Y) (keys d n)

theorem support (a : Apply A B Y n) (i : Edge d) :
    i ∈ pos Y n ++ neg Y n ↔ Y i ≠ 0 := by
  rw [pos,neg,List.mem_append,mem_copies,mem_copies,mem_keys]
  unfold minus
  by_cases e : n ≤ i.extra
  · rw [a.1 _ e]; omega
  · omega

theorem rect (a : Apply A B Y n) (r : SignedRect Y) : Rect (pos Y n ++ neg Y n) :=
  fun i hi j hj => r i j ((support a i).mp hi) ((support a j).mp hj)

theorem disjoint (Y : Counts d) (n : Nat) : ∀ i ∈ pos Y n, i ∉ neg Y n := by
  intro i h k
  have t := ((mem_copies _ _ _).mp h).2
  have q := ((mem_copies _ _ _).mp k).2
  unfold minus at q
  omega

theorem algebra (a : Apply A B Y n) (j : Edge d) :
    B j = A j + sum A (pos Y n) j - sum A (neg Y n) j := by
  rw [a.2,weighted_eq,pos,neg]
  omega

theorem short (a : Apply A B Y n) (late : ∀ i : Edge d, i.extra < w → Y i = 0)
    (j : Edge d) (hj : j.extra < w) : B j = A j := by
  have term (i : Edge d) : Y i * change A i j = 0 := by
    by_cases h : i.extra < w
    · simp [late i h]
    have ne : i ≠ j := by rintro rfl; omega
    simp [change,produce,ne,show ¬i.extra < j.extra by omega]
  rw [a.2,weighted]
  simp [term]
  induction keys d n with
  | nil => simp
  | cons i l ih => simpa using ih

/-- Every selected edge has duration greater than w. The common table is
admissible and each elementary step of both paths consumes a non-loop
edge actually available in the graph at that step. -/
theorem common (a : Apply A B Y n) (r : SignedRect Y) (ha : Good A) (hb : Good B)
    (late : ∀ i : Edge d, i.extra < w → Y i = 0) :
    (∀ i ∈ pos Y n ++ neg Y n, w < i.len) ∧
    ∃ Z, Good Z ∧ Expands A Z ∧ Expands B Z := by
  refine ⟨?_,signed_rectangle ha hb _ _ (rect a r) (disjoint Y n) (algebra a)⟩
  intro i hi
  have t := (support a i).mp hi
  unfold Edge.len
  have q : ¬ i.extra < w := fun p => t (late i p)
  omega

def toRow (a : Apply A B Y n) (r : SignedRect Y) (ha : Good A) (hb : Good B) : Row A B :=
  ⟨ha,hb,pos Y n,neg Y n,rect a r,disjoint Y n,algebra a⟩

theorem conjugacy (a : Apply A B Y n) (r : SignedRect Y) (ha : Good A) (hb : Good B) :
    Nonempty (Conj A B) := (toRow a r ha hb).conj

theorem left (a : Apply A B Y n) (r : SignedRect Y)
    (fix : ∀ i : Edge d, i.src = s → Y i = 0) : Step s A B :=
  .left _ _ (rect a r) (fun i hi e => (support a i).mp hi (fix i e)) (algebra a)

theorem right (a : Apply (transpose A) (transpose B) Y n) (r : SignedRect Y)
    (fix : ∀ i : Edge d, i.src = s → A i = B i) : Step s A B :=
  .right _ _ (rect a r) fix (algebra a)

theorem nodup (d n : Nat) : (keys d n).Nodup := by
  have nd : (List.finRange d).Nodup := by
    unfold List.Nodup; rw [List.pairwise_iff_getElem]; simp; intros; omega
  unfold keys List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {_ _} ne eq => ne (congrArg Edge.extra eq)) List.nodup_range
    · refine List.Pairwise.imp ?_ nd
      intro a b ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Edge.dst eq)
  · refine List.Pairwise.imp ?_ nd
    intro a b ne x hx y hy eq
    obtain ⟨_,_,u⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,v⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    exact ne (congrArg Edge.src eq)

/-- Coefficient of Y·A. The condition in produce restricts the summation
to matching initial vertex and strictly smaller positive duration. -/
def product (Y A : Counts d) (n : Nat) (j : Edge d) : Int :=
  ((keys d n).map (fun i => Y i * produce A i j)).sum

theorem weighted_product (A Y : Counts d) (n : Nat)
    (bound : ∀ i, n ≤ i.extra → Y i = 0) (j : Edge d) :
    weighted A Y (keys d n) j = product Y A n j - Y j := by
  have cut (l : List (Edge d)) (h : l.Nodup) :
      weighted A Y l j = (l.map (fun i => Y i * produce A i j)).sum -
        (if j ∈ l then Y j else 0) := by
    induction l with
    | nil => simp [weighted]
    | cons i l ih =>
      obtain ⟨ne,t⟩ := List.nodup_cons.mp h
      change Y i * change A i j + weighted A Y l j = _
      rw [ih t,List.map_cons,List.sum_cons,change,Int.mul_sub]
      by_cases e : i = j
      · subst i; simp [ne]; omega
      · simp [e,Ne.symm e]; omega
  rw [cut _ (nodup d n),product]
  by_cases q : j.extra < n
  · rw [if_pos (mem_keys j |>.mpr q)]
  · rw [if_neg (fun m => q ((mem_keys _).mp m)),bound j (by omega)]

/-- The coefficientwise identity I−B=(I+Y)(I−A) suffices for the
conversion into actual ordered expansions. -/
theorem apply_iff (bound : ∀ i, n ≤ i.extra → Y i = 0) :
    Apply A B Y n ↔ ∀ j, B j = A j + product Y A n j - Y j := by
  constructor
  · intro p j
    rw [p.2,weighted_product _ _ _ bound]
    omega
  · intro p
    refine ⟨bound,fun j => ?_⟩
    rw [p,weighted_product _ _ _ bound]
    omega

/-- The signed positive and negative preparations agree exactly. -/
theorem common_table (a : Apply A B Y n) (r : SignedRect Y)
    (ha : Good A) (hb : Good B) :
    let Z := fun j => A j + sum A (pos Y n) j
    (∀ j, Z j = B j + sum B (neg Y n) j) ∧ Good Z ∧ Expands A Z ∧ Expands B Z := by
  let Z := fun j => A j + sum A (pos Y n) j
  have eq (j) : Z j = B j + sum A (neg Y n) j := by
    unfold Z; rw [algebra a,Int.sub_add_cancel]
  have ok : Good Z := by
    intro j
    by_cases h : j ∈ pos Y n
    · rw [eq]; exact Int.add_nonneg (hb _) (not_consumed ha _ _ (disjoint Y n j h))
    · exact Int.add_nonneg (ha _) (not_consumed ha _ _ h)
  have fixed (i) (hi : i ∈ neg Y n) (j : Edge d) (e : i.dst = j.src) : B j = A j := by
    have ne (k) (hk : k ∈ pos Y n ++ neg Y n) : k.src ≠ j.src := by
      rw [← e]; exact rect a r k hk i (by simp [hi])
    rw [algebra a,untouched_sum A _ j (fun k h => ne k (List.mem_append_left _ h)),
        untouched_sum A _ j (fun k h => ne k (List.mem_append_right _ h))]
    simp
  refine ⟨?_,ok,schedule (A := A) ha ok (pos Y n) ?_ (fun _ _ _ _ => rfl) (fun _ => rfl),
    schedule (A := A) hb ok (neg Y n) ?_ fixed eq⟩
  · intro j
    change Z j = _
    rw [eq j]
    have aux (l : List (Edge d)) (sub : l ⊆ neg Y n) : sum A l j = sum B l j := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        obtain ⟨hi,h⟩ := List.cons_subset.mp sub
        rw [sum,sum,ih h]
        unfold change produce
        split <;> simp [fixed i hi]
    rw [aux _ (List.Subset.refl _)]
  · exact fun i hi j hj => rect a r i (List.mem_append_left _ hi) j (List.mem_append_left _ hj)
  · exact fun i hi j hj => rect a r i (List.mem_append_right _ hi) j (List.mem_append_right _ hj)

end SFTDimension.Rectangle.Positive.Coeff

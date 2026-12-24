import SFTDimension.Wandering
import SFTDimension.AllSFT

/-!
# Fixed points joined through an arbitrary acyclic graph

The allowed recurrent vertices have one loop and may receive or send
connecting paths, but cannot do both. The remaining vertices may branch
and merge, and connecting paths need not have the same length.

We eliminate one transient vertex at a time by elementary strong shift
equivalence. The unit loop at the start of a path absorbs the extra time.
After deletion of the resulting empty rows we can use Wandering.correct.
-/

namespace SFTDimension.WanderExtra
open Bipartite Topology
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

private def mat (row : Fin d → Fin e → Nat) : Mat d e :=
  Mat.fromRows (fun i j => (row i j : Int)) (fun _ _ => Int.natCast_nonneg _)

@[simp] private theorem entry (row : Fin d → Fin e → Nat) (i j) :
    mult (mat row) i j = row i j := by
  rw [mult,mat,Mat.fromRows_unit, Int.toNat_natCast]

private theorem ext {P Q : Mat d e} (h : ∀ i j, mult P i j = mult Q i j) : P = Q := by
  apply Mat.ext
  apply funext
  apply Mat.by_rows
  intro i
  funext j
  rw [← mult_cast,← mult_cast,h]

private theorem nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

private theorem delta (i : Fin d) (a : Nat) :
    ((List.finRange d).map (fun k => if i = k then a else 0)).sum = a := by
  have aux (l : List (Fin d)) (h : l.Nodup) :
      (l.map (fun k => if i = k then a else 0)).sum = if i ∈ l then a else 0 := by
    induction l with
    | nil => simp
    | cons k l ih =>
      obtain ⟨hk,ht⟩ := List.nodup_cons.mp h
      by_cases hi : i = k
      · subst k; rw [List.map_cons, List.sum_cons, ih ht]; simp [hk]
      · rw [List.map_cons, List.sum_cons, ih ht]; simp [hi]
  simpa using aux _ (nd d)

private theorem add_sum (l : List (Fin d)) (f g : Fin d → Nat) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- Only sources and sinks carry loops. The rank strictly increases
along every edge between loopless vertices. -/
def Short (A : Mat d d) : Prop :=
  (∀ i, mult A i i ≤ 1) ∧
  (∀ i t j, i ≠ t → j ≠ t → 0 < mult A i t → 0 < mult A t j → mult A t t = 0) ∧
  ∃ r : Fin d → Nat, ∀ i j, mult A i i = 0 → mult A j j = 0 →
    0 < mult A i j → r i < r j

def Ready (A : Mat d d) (t : Fin d) : Prop :=
  ∀ i, 0 < mult A i t → mult A i i = 1

instance (A : Mat d d) (t : Fin d) : Decidable (Ready A t) := by
  unfold Ready
  infer_instance

/-- Retain all indices while deleting t. Each path i → t → j contributes
one new edge i → j. -/
def bypass (A : Mat d d) (t : Fin d) : Mat d d :=
  mat fun i j => if i = t ∨ j = t then 0 else mult A i j + mult A i t * mult A t j

theorem mult_bypass (A : Mat d d) (t i j : Fin d) :
    mult (bypass A t) i j = if i = t ∨ j = t then 0
      else mult A i j + mult A i t * mult A t j := entry _ _ _

variable {t : Fin d}

private theorem source (h : Short A) (z : mult A t t = 0) (p : Ready A t)
    {k : Fin d} (pos : 0 < mult A k t) (i : Fin d) :
    mult A i k = if i = k then 1 else 0 := by
  have loop := p k pos
  have ne : t ≠ k := by rintro rfl; omega
  by_cases eq : i = k
  · subst i; simp [loop]
  rw [if_neg eq]
  exact Nat.eq_zero_of_not_pos fun hi => by
    have := h.2.1 i k t eq ne hi pos
    omega

theorem bypass_step (h : Short A) (z : mult A t t = 0) (p : Ready A t) :
    Strong A (bypass A t) := by
  let S := mat fun i j => if j = t then 0 else mult A i j
  let R := mat fun (i k : Fin d) =>
    (if i = t then 0 else if i = k then 1 else 0) + (if t = k then mult A i t else 0)
  apply Strong.step S R
  · apply ext
    intro i j
    rw [mul_sum]
    by_cases hj : t = j
    · subst j
      refine Eq.trans ?_ (delta i (mult A i t))
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      simp only [S,R,entry]
      by_cases hkt : k = t
      · subst k; by_cases hit : i = t
        · subst i; simp [z]
        · simp [hit]
      simp only [if_neg hkt,if_true,Nat.zero_add]
      by_cases hk : 0 < mult A k t
      · rw [source h z p hk i]
        by_cases hi : i = k
        · subst i; simp
        · simp [hi]
      · have hk' := Nat.eq_zero_of_not_pos hk
        by_cases hi : i = k
        · subst i; simp [hk']
        · simp [hi,hk']
    · refine Eq.trans ?_ (delta j (mult A i j))
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      simp only [S,R,entry,if_neg hj]
      by_cases e : j = k
      · subst k; simp [Ne.symm hj]
      · simp [e,Ne.symm e]
  · apply ext
    intro i j
    rw [mul_sum]
    let f := fun k => if i = k then (if i = t then 0 else mult S i j) else 0
    let g := fun k => if t = k then mult A i t * mult S t j else 0
    refine Eq.trans (b := ((List.finRange d).map (fun k => f k + g k)).sum) ?_ ?_
    · apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      simp only [R,entry,Nat.add_mul,f,g]
      congr 1
      · by_cases eq : i = k
        · subst k; simp; split <;> simp
        · simp [eq]
      · by_cases eq : t = k
        · subst k; simp
        · simp [eq]
    rw [add_sum]
    unfold f g
    rw [delta,delta,mult_bypass]
    simp only [S,entry]
    by_cases hj : j = t
    · simp [hj]
    by_cases hi : i = t
    · subst i
      simp [hj,z]
    · simp [hi,hj]

theorem diag (h : Short A) (z : mult A t t = 0) (p : Ready A t) (i : Fin d) :
    mult (bypass A t) i i = mult A i i := by
  rw [mult_bypass]
  by_cases e : i = t
  · subst i; simp [z]
  by_cases a : 0 < mult A i t
  · have := source h z p a t
    rw [if_neg (Ne.symm e)] at this
    simp [e,this]
  · simp [e, Nat.eq_zero_of_not_pos a]

private theorem lift_edge {i j : Fin d} (a : 0 < mult (bypass A t) i j) :
    i ≠ t ∧ j ≠ t ∧ (0 < mult A i j ∨ 0 < mult A i t ∧ 0 < mult A t j) := by
  rw [mult_bypass] at a
  split at a
  · omega
  next h =>
    simp only [not_or] at h
    refine ⟨h.1,h.2,?_⟩
    rcases Nat.add_pos_iff_pos_or_pos.mp a with c|c
    · exact .inl c
    · right
      have nz := Nat.ne_of_gt c
      rw [Ne, Nat.mul_eq_zero,not_or] at nz
      omega

theorem short_bypass (h : Short A) (z : mult A t t = 0) (p : Ready A t) :
    Short (bypass A t) := by
  refine ⟨fun i => (diag h z p i) ▸ h.1 i, ?_, ?_⟩
  · intro i k j ne ne' a b
    rw [diag h z p]
    obtain ⟨_,hne,ea⟩ := lift_edge a
    obtain ⟨_,_,eb⟩ := lift_edge b
    rcases ea with ai|⟨_,at'⟩ <;> rcases eb with bj|⟨bt,_⟩
    · exact h.2.1 i k j ne ne' ai bj
    · exact h.2.1 i k t ne (Ne.symm hne) ai bt
    · exact h.2.1 t k j (Ne.symm hne) ne' at' bj
    · exact h.2.1 t k t (Ne.symm hne) (Ne.symm hne) at' bt
  · obtain ⟨r,hr⟩ := h.2.2
    refine ⟨r,?_⟩
    intro i j zi zj a
    rw [diag h z p] at zi zj
    rcases (lift_edge a).2.2 with old|⟨it,_⟩
    · exact hr i j zi zj old
    · have := p i it
      omega

/-- Eliminate a ready vertex if possible. Each vertex is considered at
most once for elimination, although the search rescans the list. -/
def run (A : Mat d d) (l : List (Fin d)) : Nat → Mat d d
  | 0 => A
  | n+1 => match l.find? (fun i => decide (Ready A i)) with
    | none => A
    | some t => run (bypass A t) (l.erase t) n

def Terminal (A : Mat d d) : Prop :=
  ∀ i, mult A i i = 0 → ∀ j, mult A i j = 0

private theorem min_rank (r : Fin d → Nat) (l : List (Fin d)) (h : l ≠ []) :
    ∃ t ∈ l, ∀ i ∈ l, r t ≤ r i := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    by_cases he : l = []
    · subst l; exact ⟨k,by simp, by simp⟩
    obtain ⟨t,ht,least⟩ := ih he
    by_cases e : r k ≤ r t
    · refine ⟨k,by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|a
      · exact Nat.le_refl _
      · exact Nat.le_trans e (least i a)
    · refine ⟨t,List.mem_cons_of_mem k ht,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|a
      · omega
      · exact least i a

private theorem run_spec (h : Short A) (l : List (Fin d)) (n : Nat)
    (len : l.length ≤ n)
    (eligible : ∀ i ∈ l, mult A i i = 0)
    (exhaust : ∀ i, mult A i i = 0 → i ∉ l → ∀ j, mult A i j = 0) :
    Strong A (run A l n) ∧ Short (run A l n) ∧ Terminal (run A l n) := by
  induction n generalizing A l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨.refl _, h, fun i zi => exhaust i zi (by simp [this])⟩
  | succ n ih =>
    rw [run]
    split
    next none =>
      have empty : l = [] := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨r,hr⟩ := h.2.2
        obtain ⟨t,ht,min⟩ := min_rank r l ne
        apply List.find?_eq_none.mp none t ht
        apply decide_eq_true
        intro i a
        have b := h.1 i
        by_cases e : mult A i i = 0
        · by_cases inside : i ∈ l
          · have := hr i t e (eligible t ht) a
            have := min i inside
            omega
          · have := exhaust i e inside t
            omega
        · omega
      exact ⟨.refl _, h, fun i zi => exhaust i zi (by simp [empty])⟩
    next t found =>
      have ht := List.mem_of_find?_eq_some found
      have z := eligible t ht
      have p : Ready A t := of_decide_eq_true (List.find?_some (p := fun i => decide (Ready A i)) found)
      have step := bypass_step h z p
      have small := short_bypass h z p
      have l' : (l.erase t).length ≤ n := by
        rw [List.length_erase_of_mem ht]
        omega
      have el' : ∀ i ∈ l.erase t, mult (bypass A t) i i = 0 := by
        intro i hi
        rw [diag h z p, eligible i (List.mem_of_mem_erase hi)]
      have ex' : ∀ i, mult (bypass A t) i i = 0 → i ∉ l.erase t →
          ∀ j, mult (bypass A t) i j = 0 := by
        intro i zi out j
        rw [diag h z p] at zi
        rw [mult_bypass]
        by_cases e : i = t
        · simp [e]
        have ex := exhaust i zi (fun hi => out ((List.mem_erase_of_ne e).mpr hi))
        simp [ex]
      obtain ⟨s,a,b⟩ := ih small _ l' el' ex'
      exact ⟨.trans step s,a,b⟩

def drain (A : Mat d d) : Mat d d :=
  let l := (List.finRange d).filter fun i => decide (mult A i i = 0)
  run A l l.length

theorem drain_spec (h : Short A) :
    Strong A (drain A) ∧ Short (drain A) ∧ Terminal (drain A) := by
  unfold drain
  apply run_spec h _ _ (Nat.le_refl _)
  · intro i hi
    simpa using hi
  · intro i zi out
    exact False.elim (out (by simp [zi]))

def active (A : Mat d d) := (List.finRange d).filter fun i => decide (mult A i i = 1)

private theorem active_inj (A : Mat d d) : Function.Injective (active A).get := by
  intro i j e
  have hn : (active A).Nodup := List.Pairwise.filter _ (nd d)
  have g := List.pairwise_iff_getElem.mp hn
  have a : ¬ i.val < j.val := fun h => g i.val j.val i.isLt j.isLt h e
  have b : ¬ j.val < i.val := fun h => g j.val i.val j.isLt i.isLt h e.symm
  exact Fin.ext (by omega)

def core (A : Mat d d) : Mat (active A).length (active A).length :=
  mat fun i j => mult A ((active A).get i) ((active A).get j)

theorem shape_core (h : Short A) : Wandering.Shape (core A) := by
  have unit (i : Fin (active A).length) :
      mult A ((active A).get i) ((active A).get i) = 1 := by
    have a := List.get_mem (active A) i
    exact of_decide_eq_true (List.mem_filter.mp a).2
  simp only [Wandering.Shape,core,entry]
  refine ⟨unit,?_⟩
  intro i j k ij jk
  by_cases a : 0 < mult A ((active A).get i) ((active A).get j)
  · right
    apply Nat.eq_zero_of_not_pos
    intro b
    have := h.2.1 _ _ _ (fun e => ij (active_inj A e))
      (fun e => jk (active_inj A e.symm)) a b
    have := unit j
    omega
  · exact .inl (Nat.eq_zero_of_not_pos a)

theorem compress (h : Short A) (q : Terminal A) : Strong A (core A) := by
  let v := (active A).get
  let P := mat fun i j => if i = v j then 1 else 0
  let Q := mat fun i j => mult A (v i) j
  apply Strong.step P Q
  · apply ext
    intro i j
    rw [mul_sum]
    by_cases loop : mult A i i = 1
    · have act : i ∈ active A := by simp [active,loop]
      obtain ⟨k,eq⟩ := List.mem_iff_get.mp act
      subst i
      refine Eq.trans ?_ (delta k _)
      apply congrArg List.sum
      apply List.map_congr_left
      intro b _
      by_cases e : k = b
      · subst b; simp [P,Q,v]
      · have : (active A).get k ≠ v b := fun he => e (active_inj A he)
        simp only [P,Q,entry,if_neg e, if_neg this,Nat.zero_mul]
    · have diag0 : mult A i i = 0 := by have := h.1 i; omega
      rw [q i diag0 j]
      have absent (b) : i ≠ v b := by
        intro e
        have act : i ∈ active A := e.symm ▸ List.get_mem (active A) b
        simp [active,loop] at act
      simp only [P,entry,if_neg (absent _),Nat.zero_mul]
      induction List.finRange (active A).length with
      | nil => simp
      | cons a l ih => simp [ih]
  · apply ext
    intro i j
    rw [mul_sum,core,entry]
    refine Eq.trans ?_ (delta (v j) _)
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases eq : v j = k
    · subst k; simp [P,Q,v]
    · simp [P,Q,eq,Ne.symm eq]

def normal (A : Mat d d) := core (drain A)

theorem reduction (h : Short A) :
    Strong A (normal A) ∧ Wandering.Shape (normal A) := by
  obtain ⟨s,a,b⟩ := drain_spec h
  exact ⟨.trans s (compress a b),shape_core a⟩

def check (A : Mat d d) (B : Mat e e) := Wandering.check (normal A) (normal B)

theorem correct (h : Short A) (k : Short B) : check A B = true ↔ Conjugate A B := by
  obtain ⟨s,a⟩ := reduction h
  obtain ⟨t,b⟩ := reduction k
  rw [check, Wandering.correct a b,AllSFT.conjugate_iff,AllSFT.conjugate_iff]
  exact ⟨fun f => .trans s (.trans f t.symm), fun f => .trans s.symm (.trans f t)⟩

def decideConjugate (h : Short A) (k : Short B) : Decidable (Conjugate A B) :=
  decidable_of_iff (check A B = true) (correct h k)

/-- A rank can be bounded by replacing each value with the number of
vertices of smaller rank. This makes the domain of the procedure decidable. -/
private theorem bounded (r : Fin d → Nat) :
    ∃ s : Fin d → Fin (d+1), ∀ i j, r i < r j → s i < s j := by
  let p := fun i k => decide (r k < r i)
  let l := fun i => (List.finRange d).filter (p i)
  have size (i) : (l i).length < d+1 := by
    have := List.length_filter_le (p i) (List.finRange d)
    rw [List.length_finRange] at this
    exact Nat.lt_succ_of_le this
  refine ⟨fun i => ⟨_,size i⟩,?_⟩
  intro i j h
  change (l i).length < (l j).length
  have eq : l i = (l j).filter (p i) := by
    unfold l
    rw [List.filter_filter]
    apply List.filter_congr
    intro k _
    by_cases e : r k < r i
    · simp [p,e,Nat.lt_trans e h]
    · simp [p,e]
  rw [eq]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨i,by simp [l,p,h], by simp [p]⟩

def accepts (A : Mat d d) : Bool :=
  decide ((∀ i, mult A i i ≤ 1) ∧
    (∀ i t j, i ≠ t → j ≠ t → 0 < mult A i t → 0 < mult A t j → mult A t t = 0)) &&
  Wandering.anyMap (d+1) d (fun r => decide (∀ i j,
    mult A i i = 0 → mult A j j = 0 → 0 < mult A i j → r i < r j))

theorem accepts_iff (A : Mat d d) : accepts A = true ↔ Short A := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,Wandering.anyMap_iff]
  constructor
  · rintro ⟨⟨h,k⟩,r,p⟩
    exact ⟨h,k,fun i => (r i).val, p⟩
  · rintro ⟨h,k,r,p⟩
    obtain ⟨s,t⟩ := bounded r
    exact ⟨⟨h,k⟩,s,fun i j a b c => t i j (p i j a b c)⟩

instance (A : Mat d d) : Decidable (Short A) :=
  decidable_of_iff (accepts A = true) (accepts_iff A)

def classify (A : Mat d d) (B : Mat e e) : Option Bool :=
  if Short A ∧ Short B then some (check A B) else none

theorem classify_spec (A : Mat d d) (B : Mat e e) :
    match classify A B with
    | none => ¬ (Short A ∧ Short B)
    | some b => Short A ∧ Short B ∧ (b = true ↔ Conjugate A B) := by
  by_cases h : Short A ∧ Short B
  · rw [classify, if_pos h]
    exact ⟨h.1,h.2,correct h.1 h.2⟩
  · rw [classify, if_neg h]
    exact h

theorem short_of_shape (h : Wandering.Shape A) : Short A :=
  ⟨fun i => Nat.le_of_eq (h.1 i),
   fun i k j ne ne' a b => by
     have := h.2 i k j ne (Ne.symm ne')
     omega,
   fun _ => 0, fun i _ z => by have := h.1 i; omega⟩

end SFTDimension.WanderExtra

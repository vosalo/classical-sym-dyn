import SFTDimension.LocalDecision

/-!
For a fixed future marker schedule with r possible words per return,
a one-sided tail has alphabet Fin r, and a finite incoming collar
has a choices. A bijection to the corresponding model with b choices
which ignores the collar sufficiently far into the future forces a
to divide b*r^n. This uses actual finite fibers, not a measure argument.
The reverse implication with inverse locality gives mutual divisibility
up to powers of r. No hypothesis that the bijection is a shift map is
needed for this abstract count.
-/
namespace SFTDimension.BoundaryMultiplicity
open LocalDecision
noncomputable section
open Classical

private theorem range_nd (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

private theorem nd_map {α β : Type} (f : α → β) (inj : Function.Injective f)
    {l : List α} (nd : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact nd.imp (fun ne eq => ne (inj eq))

private theorem nd_flat {α β : Type} {l : List α} {f : α → List β}
    (nd : l.Nodup) (h : ∀ a, (f a).Nodup)
    (disj : ∀ a b, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => h a,nd.imp ?_⟩
  intro a b ne x hx y hy eq
  subst y
  exact disj a b ne x hx hy

private def distinct {α : Type} (l : List α) : List α :=
  match l with
  | [] => []
  | a::l => if a ∈ distinct l then distinct l else a::distinct l

private theorem distinct_mem {α : Type} (l : List α) (a : α) :
    a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons b l ih =>
    unfold distinct
    split <;> simp_all [List.mem_cons]
    intro e
    subst a
    exact ih.mp (by assumption)

private theorem distinct_nd {α : Type} (l : List α) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    unfold distinct
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

private theorem length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sublist : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sublist
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

private theorem vectors_nd {α : Type} {ys : List α} (nd : ys.Nodup) (n : Nat) :
    (vectors ys n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    unfold vectors
    apply nd_flat nd
    · intro a
      apply nd_map _ _ ih
      intro f g eq
      funext i
      exact congrFun eq i.succ
    · intro a b ne x h1 h2
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h1
      obtain ⟨v,_,eq⟩ := List.mem_map.mp h2
      exact ne (congrFun eq 0).symm

private theorem vectors_length {α : Type} (l : List α) (n : Nat) :
    (vectors l n).length = l.length^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    simp only [vectors,List.length_flatMap,List.length_map,ih,List.map_const',
      List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

abbrev Model (a r : Nat) := Fin a × (Nat → Fin r)

def splice {r n : Nat} (w : Fin n → Fin r) (y : Nat → Fin r) : Nat → Fin r :=
  fun i => if h : i < n then w ⟨i,h⟩ else y i

private theorem splice_inj {r n : Nat} (y : Nat → Fin r) :
    Function.Injective (fun w : Fin n → Fin r => splice w y) := by
  intro f g eq
  funext i
  have h := congrFun eq i.val
  simpa [splice,i.isLt] using h

/-- All points with a fixed tail after n, enumerated without repetitions. -/
def fiber (a : Nat) {r : Nat} (y : Nat → Fin r) (n : Nat) : List (Model a r) :=
  (List.finRange a).flatMap (fun i =>
    (vectors (List.finRange r) n).map (fun w => (i,splice w y)))

theorem fiber_mem {a r n : Nat} {y : Nat → Fin r} (x : Model a r) :
    x ∈ fiber a y n ↔ ∀ j, n ≤ j → x.2 j = y j := by
  constructor
  · intro h j hj
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hi
    simp [splice,show ¬ j<n by omega]
  · intro h
    refine List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr
      ⟨fun i => x.2 i.val,mem_vectors List.mem_finRange _,?_⟩⟩
    apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j<n
      · simp [splice,hj]
      · simp [splice,hj,h j (by omega)]

theorem fiber_length {r : Nat} (a : Nat) (y : Nat → Fin r) (n : Nat) :
    (fiber a y n).length = a*r^n := by
  simp [fiber,List.length_flatMap,List.length_map,vectors_length,List.map_const',
      List.sum_replicate_nat]

theorem fiber_nd {r : Nat} (a : Nat) (y : Nat → Fin r) (n : Nat) :
    (fiber a y n).Nodup := by
  unfold fiber
  apply nd_flat (range_nd a)
  · intro a
    apply nd_map _ _ (vectors_nd (range_nd r) n)
    intro w v eq
    exact splice_inj y (congrArg Prod.snd eq)
  · intro i j ne x hx hy
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq).symm

/-- Any finite set saturated over the first coordinate has cardinal
divisible by its number of possible first coordinates. -/
theorem saturated_dvd {a : Nat} {T : Type} (l : List (Fin a × T))
    (nd : l.Nodup)
    (closed : ∀ i j t, (i,t) ∈ l → (j,t) ∈ l) : a ∣ l.length := by
  let tails := distinct (l.map Prod.snd)
  let rect := tails.flatMap (fun t => (List.finRange a).map (fun i => (i,t)))
  have rn : rect.Nodup := by
    apply nd_flat (distinct_nd _)
    · intro t
      apply nd_map _ _ (range_nd a)
      intro i j eq
      exact congrArg Prod.fst eq
    · intro s t ne x hx ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,eq⟩ := List.mem_map.mp ht
      exact ne (congrArg Prod.snd eq).symm
  have mem : ∀ x, x ∈ l ↔ x ∈ rect := by
    intro x
    constructor
    · intro hx
      exact List.mem_flatMap.mpr ⟨x.2,(distinct_mem _ _).mpr
        (List.mem_map.mpr ⟨x,hx,rfl⟩),List.mem_map.mpr ⟨x.1,List.mem_finRange _,rfl⟩⟩
    · intro hx
      obtain ⟨t,mt,ht⟩ := List.mem_flatMap.mp hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp ((distinct_mem _ _).mp mt)
      rcases p with ⟨j,u⟩
      change u=t at eq
      subst u
      exact closed j i t hp
  have eq : l.length = rect.length := Nat.le_antisymm
    (length_le nd (fun _ hx => (mem _).mp hx))
    (length_le rn (fun _ hx => (mem _).mpr hx))
  refine ⟨tails.length,?_⟩
  rw [eq]
  simp [rect,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

structure BoundaryIso (a b r : Nat) where
  act : Model a r → Model b r
  inv : Model b r → Model a r
  left : ∀ x, inv (act x) = x
  right : ∀ y, act (inv y) = y

/-- At sufficiently late output positions the finite left collar is invisible. -/
def Forgets {a b r : Nat} (h : BoundaryIso a b r) (n : Nat) : Prop :=
  ∀ (i j : Fin a) (x : Nat → Fin r) k, n ≤ k →
    (h.act (i,x)).2 k = (h.act (j,x)).2 k

theorem dvd {a b r n : Nat} (h : BoundaryIso a b r) (f : Forgets h n)
    (y : Nat → Fin r) : a ∣ b*r^n := by
  let l := (fiber b y n).map h.inv
  have eq : l.length = b*r^n := by simp [l,fiber_length]
  rw [←eq]
  apply saturated_dvd l
  · apply nd_map _ _ (fiber_nd b y n)
    intro x y he
    simpa only [h.right] using congrArg h.act he
  · intro i j t ht
    obtain ⟨x,hx,he⟩ := List.mem_map.mp ht
    have hact : h.act (i,t) = x := by rw [←he,h.right]
    refine List.mem_map.mpr ⟨h.act (j,t),(fiber_mem _).mpr ?_,h.left _⟩
    intro k hk
    rw [←f i j t k hk,hact]
    exact (fiber_mem x).mp hx k hk

def BoundaryIso.flip {a b r : Nat} (h : BoundaryIso a b r) : BoundaryIso b a r :=
  ⟨h.inv,h.act,h.right,h.left⟩

theorem mutual_dvd {a b r n m : Nat} (h : BoundaryIso a b r)
    (f : Forgets h n) (g : Forgets h.flip m) (y : Nat → Fin r) :
    a ∣ b*r^n ∧ b ∣ a*r^m := ⟨dvd h f y,dvd h.flip g y⟩

/-- A schedule with exactly one return word cannot absorb a mismatch
of incoming collar multiplicities. -/
theorem unique_return {a b n m : Nat} (h : BoundaryIso a b 1)
    (f : Forgets h n) (g : Forgets h.flip m) : a=b := by
  have z := mutual_dvd h f g (fun _ => 0)
  simp at z
  exact Nat.dvd_antisymm z.1 z.2

end
end SFTDimension.BoundaryMultiplicity

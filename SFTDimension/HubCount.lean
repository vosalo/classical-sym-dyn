import SFTDimension.HubCode

/-!
Executable enumeration of first-return words and finite injections
between periodic point sets. This is a reference algorithm. The
enumeration goes through all closed words, without a space bound.
-/
namespace SFTDimension.Hub
open OrbitCount
variable {d e n L : Nat} {A : Mat d d} {B : Mat e e} {H : Hub A} {K : Hub B}

section Lists
variable {α : Type} [DecidableEq α]

private def uniqueList : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then uniqueList xs else a :: uniqueList xs

private theorem mem_uniqueList (a : α) (xs : List α) : a ∈ uniqueList xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons b xs ih =>
    rw [uniqueList]
    split
    next h =>
      rw [ih,List.mem_cons]
      exact ⟨.inr,by rintro (rfl | hx) <;> assumption⟩
    next => simp [ih]

private theorem nodup_uniqueList (xs : List α) : (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    rw [uniqueList]
    split
    · exact ih
    next h => exact List.nodup_cons.mpr ⟨mt (mem_uniqueList _ _).mp h,ih⟩

private theorem length_le {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sub
    have le := ih (ys := ys.erase x) hn (by
      intro q hq
      have ne : q ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

private theorem onto_of_finite (xs : List α) (all : ∀ a, a ∈ xs)
    (f : α → α) (inj : Function.Injective f) : Function.Surjective f := by
  intro a
  apply Classical.byContradiction
  intro no
  have nd : (a :: (uniqueList xs).map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · intro h
      obtain ⟨b,_,hb⟩ := List.mem_map.mp h
      exact no ⟨b,hb⟩
    · apply List.pairwise_map.mpr
      exact (nodup_uniqueList xs).imp (fun ne eq => ne (inj eq))
  have le := length_le (ys := uniqueList xs) nd
    (fun {_} _ => (mem_uniqueList _ _).mpr (all _))
  simp at le
  omega

end Lists

abbrev Fixed (A : Mat d d) (n : Nat) := {x : Point A // 0 < n ∧ x.shift n = x}

def periodic (A : Mat d d) (n : Nat) : List (Fixed A n) :=
  (fixed A n).attach.map fun x => ⟨x.val,mem_fixed.mp x.property⟩

theorem mem_periodic (x : Fixed A n) : x ∈ periodic A n :=
  List.mem_map.mpr ⟨⟨x.val,mem_fixed.mpr x.property⟩,List.mem_attach _ _,rfl⟩

instance fixedEq : DecidableEq (Fixed A n) := fun x y =>
  if h : Window n x.val y.val then
    isTrue (Subtype.ext (window_eq x.property.1 x.property.2 y.property.2 h))
  else isFalse (fun eq => h (by subst y; exact fun _ => rfl))

instance returnEq : DecidableEq (H.Return n) := fun x y =>
  if h : Window n x.val y.val then
    isTrue (Subtype.ext (window_eq x.property.1 x.property.2.1 y.property.2.1 h))
  else isFalse (fun eq => h (by subst y; exact fun _ => rfl))

def readReturn (H : Hub A) (x : Fixed A n) : Option (H.Return n) :=
  if h : H.Hit x.val 0 ∧ ∀ k : Fin n, 0 < k.val → ¬ H.Hit x.val k.val then
    some ⟨x.val,x.property.1,x.property.2,h⟩
  else none

def returns (H : Hub A) (n : Nat) : List (H.Return n) :=
  uniqueList ((periodic A n).filterMap H.readReturn)

theorem mem_returns (u : H.Return n) : u ∈ H.returns n := by
  apply (mem_uniqueList _ _).mpr
  let z : Fixed A n := ⟨u.val,u.property.1,u.property.2.1⟩
  exact List.mem_filterMap.mpr ⟨z,mem_periodic _,dif_pos u.property.2.2⟩

theorem distinct_returns (H : Hub A) (n : Nat) : (H.returns n).Nodup :=
  nodup_uniqueList _

/-- Number of length-n first returns to the designated vertex, with
parallel copies distinguished and a specified starting time. -/
def count (H : Hub A) (n : Nat) := (H.returns n).length

def unrank (H : Hub A) (n : Nat) (i : Fin (H.count n)) : H.Return n :=
  (H.returns n).get i

noncomputable def index (u : H.Return n) : Fin (H.count n) :=
  Classical.choose (List.get_of_mem (mem_returns u))

@[simp] theorem unrank_index (u : H.Return n) : H.unrank n (index u) = u :=
  Classical.choose_spec (List.get_of_mem (mem_returns u))

theorem unrank_inj (H : Hub A) (n : Nat) : Function.Injective (H.unrank n) := by
  intro i j h
  apply Fin.ext
  apply List.getElem?_inj i.isLt (H.distinct_returns n)
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some h

@[simp] theorem index_unrank (i : Fin (H.count n)) : index (H.unrank n i) = i :=
  H.unrank_inj n (unrank_index _)

theorem count_zero (H : Hub A) : H.count 0 = 0 := by
  by_cases z : 0 < H.count 0
  · exact (Nat.lt_irrefl _ (H.unrank 0 ⟨0,z⟩).property.1).elim
  · omega

theorem count_above (H : Hub A) (gt : d < n) : H.count n = 0 := by
  by_cases z : 0 < H.count n
  · exact (Nat.not_lt_of_le (H.unrank n ⟨0,z⟩).property.gap.bound gt).elim
  · omega

/-- Match words by their positions in the two finite lists, using an
initial segment of the second list in the case of strict inequality. -/
noncomputable def embed (h : ∀ n, n ≤ L → H.count n ≤ K.count n) : H.Code K L where
  send n hn u := K.unrank n ⟨(index u).val,Nat.lt_of_lt_of_le (index u).isLt (h n hn)⟩

theorem embed_index (h : ∀ n, n ≤ L → H.count n ≤ K.count n)
    (hn : n ≤ L) (u : H.Return n) :
    (index ((embed h).send n hn u)).val = (index u).val := by
  simp [embed]

theorem embed_injective (h : ∀ n, n ≤ L → H.count n ≤ K.count n)
    (n : Nat) (hn : n ≤ L) : Function.Injective ((embed h).send n hn) := by
  intro u v eq
  have e : index u = index v := by
    apply Fin.ext
    rw [←embed_index h hn u,←embed_index h hn v,eq]
  simpa only [unrank_index] using congrArg (H.unrank n) e

theorem embed_left (h : ∀ n, n ≤ L → H.count n ≤ K.count n)
    (g : ∀ n, n ≤ L → K.count n ≤ H.count n)
    (n : Nat) (hn : n ≤ L) (u : H.Return n) :
    (embed g).send n hn ((embed h).send n hn u) = u := by
  have e : index ((embed g).send n hn ((embed h).send n hn u)) = index u := by
    apply Fin.ext
    rw [embed_index,embed_index]
  simpa only [unrank_index] using congrArg (H.unrank n) e

theorem periodic_surjective (F : BlockIso A B) (f : H.Code K n)
    (inj : ∀ m (h : m ≤ n), Function.Injective (f.send m h)) (v : Fixed B n) :
    ∃ x : Fixed A n, f.act (H.bounded_period x.property.1 x.property.2) = v.val := by
  let toA : Fixed B n → Fixed A n := fun z =>
    ⟨F.inv z.val,z.property.1,(F.flip.period _ _).mpr z.property.2⟩
  let act : Fixed A n → Fixed B n := fun x =>
    ⟨f.act (H.bounded_period x.property.1 x.property.2),x.property.1,f.period _ x.property.2⟩
  have ji : Function.Injective (act ∘ toA) := by
    intro x y he
    have eq : (toA x).val = (toA y).val :=
      f.injective inj (p := H.bounded_period (toA x).property.1 (toA x).property.2)
        (q := H.bounded_period (toA y).property.1 (toA y).property.2) (congrArg Subtype.val he)
    change F.inv x.val = F.inv y.val at eq
    apply Subtype.ext
    simpa only [F.right] using congrArg F.act eq
  obtain ⟨z,eq⟩ := onto_of_finite (periodic B n) mem_periodic _ ji v
  exact ⟨toA z,congrArg Subtype.val eq⟩

end SFTDimension.Hub

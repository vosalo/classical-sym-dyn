import SFTDimension.RelativeFiniteDecision

/-! The precise implication from a stable lower cardinality bound to
full order on *every* finite board. The actual K2 cardinality theorem
is not assumed as an axiom here: it is the explicit witness input. -/
namespace SFTDimension.RelativeCardinality
open LayerSymbol LayerSymbol.Poly RelativeFiniteCover RelativeFiniteDecision
open RelativeRankDescent PerronAppendWord
variable {d n : Nat}

def size : Nat → Nat
  | 0 => 1
  | k+1 => (k+2)*size k

theorem digits_length (k : Nat) : (digits k).length=size k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [digits,List.length_flatMap,List.map_const',ih,size]

private theorem finRange_nd (m : Nat) : (List.finRange m).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  simp
  intros
  omega

private theorem length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hy,hs⟩ := List.cons_subset.mp sub
    have le := ih (ys:=ys.erase x) hn (by
      intro q hq
      have ne : q≠x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (hs hq))
    have := List.length_pos_of_mem hy
    rw [List.length_erase_of_mem hy] at le
    simp only [List.length_cons]
    omega

private def trim {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::xs => if a∈xs then trim xs else a::trim xs

private theorem mem_trim {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a∈trim xs ↔ a∈xs := by
  induction xs with
  | nil => simp [trim]
  | cons b xs ih =>
    rw [trim]
    split
    next h =>
      rw [ih,List.mem_cons]
      exact ⟨.inr,by rintro (rfl|hx) <;> assumption⟩
    next => simp [ih]

private theorem trim_length {α : Type} [DecidableEq α] (xs : List α) :
    (trim xs).length≤xs.length ∧ ((trim xs).length=xs.length → xs.Nodup) := by
  induction xs with
  | nil => simp [trim]
  | cons a xs ih =>
    rw [trim]
    split
    · simp only [List.length_cons]
      exact ⟨by omega,fun e=>by have := ih.1;omega⟩
    · rename_i h
      simp only [List.length_cons,Nat.succ.injEq]
      exact ⟨by omega,fun e=>List.nodup_cons.mpr ⟨h,ih.2 e⟩⟩

private theorem full_list_nd {m : Nat} {xs : List (Fin m)} (len : xs.length=m)
    (all : ∀ a,a∈xs) : xs.Nodup := by
  have t := length_le (xs:=List.finRange m) (ys:=trim xs) (finRange_nd m)
    (fun _ h=> (mem_trim _ _).mpr (all _))
  have b := trim_length xs
  simp only [List.length_finRange] at t
  exact b.2 (by omega)

private theorem inj_map {α β : Type} (f : α → β) (xs : List α)
    (nd : (xs.map f).Nodup) {x y : α} (hx : x∈xs) (hy : y∈xs)
    (e : f x=f y) : x=y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with h|hx
    · subst x
      rcases List.mem_cons.mp hy with h|hy
      · exact h.symm
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨y,hy,e.symm⟩))
    · rcases List.mem_cons.mp hy with h|hy
      · subst y
        exact False.elim (nd.1 (List.mem_map.mpr ⟨x,hx,e⟩))
      · exact ih nd.2 hx hy

/-- A quotient set of the relative word group attaining the upper
factorial size. It suffices that a class-respecting map be onto from
the subgroup of words with identity jet. -/
structure CountWitness (d k : Nat) where
  map : W (Fin d) → Fin (size k)
  respect : ∀ {x y}, Rel k false x y → map x=map y
  onto : ∀ i, ∃ x, Jet k x ∧ map x=i

theorem count_injective (T : Triple (Fin d)) (k : Nat) (C : CountWitness d k) :
    Function.Injective (fun v : Digits k=>C.map (RelativeFiniteCover.read (computableFamily T k) v)) := by
  let F := computableFamily T k
  let f := fun v : Digits k=> C.map (RelativeFiniteCover.read F v)
  have full : ∀ a,a∈(digits k).map f := by
    intro a
    obtain ⟨w,j,e⟩ := C.onto a
    obtain ⟨v,hv⟩ := cover F j k (by omega)
    exact List.mem_map.mpr ⟨v,mem_digits v,(C.respect hv).symm.trans e⟩
  have nd := full_list_nd (xs:=(digits k).map f) (by simp [digits_length]) full
  exact fun {u v} h => inj_map f _ nd (mem_digits u) (mem_digits v) h

private theorem zero_act {T : Triple (Fin d)} {N : Nat} (F : Family T N) (k : Nat) (v : V (Fin d)) :
    (RelativeFiniteCover.read F (zeroDigits k)).act v=v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The factorial lower bound at a given degree forces that degree's
last cyclic generator to attain its entire upper order. -/
theorem full_last (T : Triple (Fin d)) (k : Nat) (C : CountWitness d (k+1))
    (a : Nat) (ha : a<k+2) (rel : Rel (k+1) false (power (symbol T (k+1)) a) 1) : a=0 := by
  let F := computableFamily T (k+1)
  let u := Digits.push (⟨a,ha⟩ : Fin (k+2)) (zeroDigits k)
  have r : Rel (k+1) false (RelativeFiniteCover.read F u) 1 := by
    have h := (power_rel (F.rel k) a).join rel
    have z : Rel (k+1) false (RelativeFiniteCover.read F (zeroDigits k)) 1 := .exactEq (zero_act F k)
    exact (h.mul z).join (.exactEq fun _=>rfl)
  have e : u=zeroDigits (k+1) := count_injective T (k+1) C
    (C.respect (r.join (read_zero _ _).sym))
  have h := congrArg (fun (v : Digits (k+1))=>match v with | .push a _=>a.val) e
  exact h

theorem fullOrder_of_counts (T : Triple (Fin d)) (n : Nat)
    (counts : ∀ k, 0<k → k≤n → Nonempty (CountWitness d k)) : FullOrder T n := by
  intro k kp kn a ha h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  obtain ⟨C⟩ := counts (j+1) (by omega) kn
  exact full_last T j C a ha h

theorem appendJet {x : W (Fin d)} (h : Jet n x) : Jet n (appendW x) := by
  intro v i k hk
  cases i using Fin.lastCases
  · rw [appendW_last]
  · rename_i i
    change crop ((appendW x).act v) i k = crop v i k
    rw [appendW_crop]
    exact h _ _ _ hk

def appendFamily {T : Triple (Fin d)} {N : Nat} (F : Family T N) :
    Family (appendTriple T) N :=
  ⟨fun k=>appendW (F.word k),fun k=>appendJet (F.jet k),
    fun k=>by rw [←append_symbol];exact appendW_rel (F.rel k)⟩

theorem append_read {T : Triple (Fin d)} {N : Nat} (F : Family T N) (v : Digits m) :
    RelativeFiniteCover.read (appendFamily F) v = appendW (RelativeFiniteCover.read F v) := by
  induction v with
  | nil => rfl
  | push a v ih =>
    simp only [RelativeFiniteCover.read]
    rw [ih]
    change power (appendW (F.word _)) a.val * appendW (RelativeFiniteCover.read F v)=
      appendW (power (F.word _) a.val)*appendW (RelativeFiniteCover.read F v)
    rw [append_power]

def padFamily {T : Triple (Fin d)} {N : Nat} (F : Family T N) :
    (s : Nat) → Family (padTriple T s) N
  | 0 => F
  | s+1 => appendFamily (padFamily F s)

theorem pad_read {T : Triple (Fin d)} {N : Nat} (F : Family T N)
    (v : Digits m) (s : Nat) :
    RelativeFiniteCover.read (padFamily F s) v=padW (RelativeFiniteCover.read F v) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change RelativeFiniteCover.read (appendFamily (padFamily F s)) v =
      appendW (padW (RelativeFiniteCover.read F v) s)
    rw [append_read,ih]

theorem padJet {x : W (Fin d)} (h : Jet n x) (s : Nat) : Jet n (padW x s) := by
  induction s with
  | zero => exact h
  | succ s ih => exact appendJet ih

/-- Stable cardinality data presented as coherent maps on finite rank
words. Onto is required only after some stabilization depending on
the target value: it is not assumed on *any* fixed board. -/
structure StableCountWitness (d k : Nat) where
  map : ∀ s, W (Fin (d+s)) → Fin (size k)
  respect : ∀ s {x y}, Rel k false x y → map s x=map s y
  compatible : ∀ s x, map (s+1) (appendW x)=map s x
  onto : ∀ i, ∃ (s : Nat) (x : W (Fin (d+s))), Jet k x ∧ map s x=i

theorem StableCountWitness.pad_map (C : StableCountWitness d k) (s : Nat) (x : W (Fin d)) :
    C.map s (padW x s)=C.map 0 x := by
  induction s with
  | zero => rfl
  | succ s ih => rw [padW,C.compatible,ih]

/-- Every stable value already occurs on the original board, by the
upper bound and the high polynomial representatives. No descent
hypothesis is used. -/
theorem stable_onto (T : Triple (Fin d)) (C : StableCountWitness d k) (i : Fin (size k)) :
    ∃ x : W (Fin d), Jet k x ∧ C.map 0 x=i := by
  obtain ⟨s,w,j,e⟩ := C.onto i
  let F := computableFamily T k
  obtain ⟨v,hv⟩ := cover (padFamily F s) j k (by omega)
  rw [pad_read] at hv
  refine ⟨RelativeFiniteCover.read F v,read_jet _ _,?_⟩
  rw [←C.pad_map s,(C.respect s hv).symm,e]

def countAt (T : Triple (Fin d)) (C : StableCountWitness d k) (s : Nat) :
    CountWitness (d+s) k :=
  ⟨C.map s,C.respect s,fun i=>by
    obtain ⟨x,j,e⟩ := stable_onto T C i
    exact ⟨padW x s,padJet j s,(C.pad_map s x).trans e⟩⟩

/-- The only additional input needed to conclude full order at every
rank is precisely the stable factorial lower bound. -/
theorem stableFullOrder_of_counts (T : Triple (Fin d)) (n : Nat)
    (counts : ∀ k, 0<k → k≤n → Nonempty (StableCountWitness d k)) : StableFullOrder T n := by
  intro s
  apply fullOrder_of_counts _ _
  intro k kp kn
  obtain ⟨C⟩ := counts k kp kn
  exact ⟨countAt T C s⟩

#print axioms stable_onto
#print axioms stableFullOrder_of_counts
end SFTDimension.RelativeCardinality

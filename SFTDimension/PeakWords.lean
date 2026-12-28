import SFTDimension.PeakFinite

/-! Explicit names for steps in finite walks. Only the vertices require
decidable equality. Different names may represent the same ordered pair. -/
namespace SFTDimension.Peak
variable {α β : Type}

def words (L : List β) : Nat → List (List β)
  | 0 => [[]]
  | n+1 => L.flatMap fun t => (words L n).map (fun w => t :: w)

theorem word_spec {L : List β} {n : Nat} {l : List β} :
    l ∈ words L n ↔ l.length = n ∧ l ⊆ L := by
  induction n generalizing l with
  | zero => cases l <;> simp [words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons t l =>
      simp only [words,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,List.cons_subset]
      constructor
      · rintro ⟨_,ht,_,hl,rfl,rfl⟩
        exact ⟨(ih.mp hl).1,ht,(ih.mp hl).2⟩
      · rintro ⟨a,b,c⟩
        exact ⟨t,b,l,ih.mpr ⟨a,c⟩,rfl,rfl⟩

theorem word_length {L : List β} {n : Nat} {l : List β} (h : l ∈ words L n) : l.length = n :=
  (word_spec.mp h).1

theorem word_subset {L : List β} {n : Nat} {l : List β} (h : l ∈ words L n) : l ⊆ L :=
  (word_spec.mp h).2

variable [DecidableEq α]

def check (src dst : β → α) (x y : α) : List β → Bool
  | [] => decide (x = y)
  | t :: w => decide (src t = x) && check src dst (dst t) y w

theorem check_walk_of_subset {src dst : β → α} {x y : α} {l L : List β}
    (h : check src dst x y l = true) (sub : l ⊆ L) :
    Walk (fun a b => ∃ t ∈ L, src t = a ∧ dst t = b) x y l.length := by
  induction l generalizing x with
  | nil =>
    simp [check] at h
    subst x
    exact .nil _
  | cons t l ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_iff] at h
    obtain ⟨a,b⟩ := List.cons_subset.mp sub
    exact .cons ⟨t,a,h.1,rfl⟩ (ih h.2 b)

theorem check_walk {src dst : β → α} {x y : α} {l : List β} (h : check src dst x y l = true) :
    Walk (fun a b => ∃ t ∈ l, src t = a ∧ dst t = b) x y l.length :=
  check_walk_of_subset h (fun _ m => m)

theorem words_iff (src dst : β → α) {L : List β} {n : Nat} {x y : α} :
    (∃ l ∈ words L n, check src dst x y l = true) ↔
    Walk (fun a b => ∃ t ∈ L, src t = a ∧ dst t = b) x y n := by
  constructor
  · rintro ⟨l,m,h⟩
    have w := check_walk_of_subset h (word_subset m)
    rw [word_length m] at w
    exact w
  · intro w
    induction w with
    | nil => exact ⟨[],by simp [words],by simp [check]⟩
    | cons p _ ih =>
      obtain ⟨t,m,rfl,rfl⟩ := p
      obtain ⟨l,a,b⟩ := ih
      exact ⟨t :: l,List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr ⟨l,a,rfl⟩⟩,by simp [check,b]⟩

#print axioms words_iff
#print axioms check_walk
end SFTDimension.Peak

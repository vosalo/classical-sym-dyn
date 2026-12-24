import SFTDimension.AllSFT

/-!
# Finite sampling of the full two-sided language

Delete edges lacking a predecessor or a successor, then extend each
remaining edge greedily to a point. Starting with these points, grow
windows by splicing a single edge onto the left of each legal window.
Every sample is a bi-infinite path, including when a window contains
wandering edges. Empty shifts have no samples.
-/

namespace SFTDimension.PointSamples
open Bipartite
variable {d : Nat} {A : Mat d d}

private def keep (l : List (Arrow A)) (a : Arrow A) : Bool :=
  (l.any fun b => b.dst == a.src) && (l.any fun b => a.dst == b.src)

private def step (l : List (Arrow A)) := l.filter (keep l)

private def prune (l : List (Arrow A)) : List (Arrow A) :=
  if (step l).length < l.length then prune (step l) else l
termination_by l.length
decreasing_by assumption

private def Stable (l : List (Arrow A)) : Prop := ∀ a ∈ l, keep l a = true

private theorem stable (l : List (Arrow A)) : Stable (prune l) := by
  rw [prune]
  split
  next h => exact stable _
  next h =>
    exact List.length_filter_eq_length_iff.mp
      (Nat.le_antisymm (List.length_filter_le _ _) (Nat.le_of_not_gt h))
termination_by l.length
decreasing_by assumption

private theorem survives (x : Point A) (l : List (Arrow A)) (hl : ∀ t, x.word t ∈ l) :
    ∀ t, x.word t ∈ prune l := by
  rw [prune]
  split
  next h =>
    apply survives x _
    intro t
    refine List.mem_filter.mpr ⟨hl t, ?_⟩
    simp only [keep, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    exact ⟨⟨x.word (t-1), hl _, by rw [x.next, show t-1+1 = t by omega]⟩,
      ⟨x.word (t+1), hl _, x.next t⟩⟩
  next => exact hl
termination_by l.length
decreasing_by assumption

/-- Use the first available continuation, in the order of edge labels. -/
private def pick (l : List (Arrow A)) (p : Arrow A → Bool) (h : l.any p = true) :
    {a : Arrow A // a ∈ l ∧ p a = true} :=
  match eq : l.find? p with
  | none => by
    exfalso
    obtain ⟨a,ha,hp⟩ := List.any_eq_true.mp h
    exact False.elim (List.find?_eq_none.mp eq a ha hp)
  | some a => ⟨a, List.mem_of_find?_eq_some eq, List.find?_some eq⟩

private abbrev Edge (l : List (Arrow A)) := {a : Arrow A // a ∈ l}

variable {l : List (Arrow A)}

private def back (h : Stable l) (a : Edge l) : {b : Edge l // b.val.dst = a.val.src} :=
  let b := pick l (fun b => b.dst == a.val.src) ((Bool.and_eq_true _ _).mp (h _ a.property)).1
  ⟨⟨b.val, b.property.1⟩, beq_iff_eq.mp b.property.2⟩

private def forth (h : Stable l) (a : Edge l) : {b : Edge l // a.val.dst = b.val.src} :=
  let b := pick l (fun b => a.val.dst == b.src) ((Bool.and_eq_true _ _).mp (h _ a.property)).2
  ⟨⟨b.val, b.property.1⟩, beq_iff_eq.mp b.property.2⟩

private def past (h : Stable l) (a : Edge l) : Nat → Edge l
  | 0 => a
  | n+1 => (back h (past h a n)).val

private def future (h : Stable l) (a : Edge l) : Nat → Edge l
  | 0 => a
  | n+1 => (forth h (future h a n)).val

private def seed (h : Stable l) (a : Edge l) : Point A where
  word
    | .ofNat n => (future h a n).val
    | .negSucc n => (past h a (n+1)).val
  next t := by
    cases t with
    | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
      exact (forth h (future h a n)).property
    | negSucc n =>
      cases n with
      | zero => exact (back h a).property
      | succ n =>
        rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
        exact (back h (past h a (n+1))).property

private def seeds (A : Mat d d) : List (Point A) :=
  let l := OrbitCount.alphabet A
  (prune l).attach.map (seed (stable l))

private theorem seeds_cover (x : Point A) (i : Int) :
    ∃ y ∈ seeds A, y.word 0 = x.word i := by
  let l := OrbitCount.alphabet A
  let a : Edge (prune l) := ⟨x.word i, survives x l (fun _ => OrbitCount.mem_alphabet _) i⟩
  exact ⟨seed (stable l) a, List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩,rfl⟩


/-- Keep the past of x up to time zero, then follow y starting at its origin. -/
private def join (x y : Point A) (link : (x.word 0).dst = (y.word 0).src) : Point A where
  word t := if t ≤ 0 then x.word t else y.word (t-1)
  next t := by
    by_cases ht : t < 0
    · rw [if_pos (by omega), if_pos (by omega)]
      exact x.next _
    by_cases he : t = 0
    · subst t
      exact link
    rw [if_neg (by omega), if_neg (by omega), show t+1-1 = t-1+1 by omega]
    exact y.next _

private def prepend (y x : Point A) : Option (Point A) :=
  if link : (x.word 0).dst = (y.word 0).src then some (join x y link) else none

/-- Prefixes of length n+1, represented by actual points beginning at time zero. -/
private def prefixes (base : List (Point A)) : Nat → List (Point A)
  | 0 => base
  | n+1 => (prefixes base n).flatMap fun y => base.filterMap (prepend y)

private theorem prefixes_cover (n : Nat) (x : Point A) (i : Int) :
    ∃ y ∈ prefixes (seeds A) n,
      ∀ t : Int, 0 ≤ t → t ≤ n → y.word t = x.word (i+t) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨y,hy,e⟩ := seeds_cover x i
    refine ⟨y,hy,?_⟩
    intro t ht hn
    rw [show t = 0 by omega, Int.add_zero]
    exact e
  | succ n ih =>
    obtain ⟨y,hy,ey⟩ := ih (i+1)
    obtain ⟨z,hz,ez⟩ := seeds_cover x i
    have link : (z.word 0).dst = (y.word 0).src := by
      rw [ez, ey 0 (by omega) (by omega), Int.add_zero]
      exact x.next _
    refine ⟨join z y link, List.mem_flatMap.mpr ⟨y,hy,List.mem_filterMap.mpr
      ⟨z,hz,by rw [prepend, dif_pos link]⟩⟩, ?_⟩
    intro t ht hn
    by_cases zero : t = 0
    · rw [zero, Int.add_zero]
      exact ez
    change (if t ≤ 0 then z.word t else y.word (t-1)) = _
    rw [if_neg (by omega), ey _ (by omega) (by omega), show i+1+(t-1) = i+t by omega]

/-- A finite collection of sample points for radius r. -/
def samples (A : Mat d d) (r : Nat) : List (Point A) :=
  (prefixes (seeds A) (2*r)).map fun y => y.shift r

/-- Sampling realizes every centered block occurring anywhere in the shift. -/
theorem covers (r : Nat) (x : Point A) (i : Int) :
    ∃ y ∈ samples A r, ∀ k : Int, -(r:Int) ≤ k → k ≤ r →
      y.word k = x.word (i+k) := by
  obtain ⟨y,hy,ey⟩ := prefixes_cover (2*r) x (i-r)
  refine ⟨y.shift r, List.mem_map.mpr ⟨y,hy,rfl⟩, ?_⟩
  intro k hk hk'
  change y.word (↑r + k) = _
  rw [ey _ (by omega) (by omega), show i-r+(r+k) = i+k by omega]

end SFTDimension.PointSamples

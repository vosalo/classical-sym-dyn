import SFTDimension.Williams

/-!
First returns for a marked vertex with acyclic deletion. A ranking of the
other vertices witnesses acyclicity. The special case of increasing edges
uses the original numbering, skipping the marked index. We allow parallel
arrows and do not require primitivity.

A return word is represented by its periodic extension with the hub
at coordinate zero. The segment lemma and the window uniqueness lemma
below justify this representation for actual numbered edges.
-/
namespace SFTDimension

open Bipartite OrbitCount PeriodBound
variable {d e n m : Nat} {A : Mat d d} {B : Mat e e}

structure Hub (A : Mat d d) where
  vertex : Fin d
  rank : Fin d → Nat
  below : ∀ i, i ≠ vertex → rank i < d - 1
  rise : ∀ a : Arrow A, a.src ≠ vertex → a.dst ≠ vertex → rank a.src < rank a.dst

namespace Hub

def ordered (v : Fin d)
    (h : ∀ i j, 0 < mult A i j → i ≠ v → j ≠ v → i.val < j.val) : Hub A where
  vertex := v
  rank i := if i.val < v.val then i.val else i.val - 1
  below i hi := by split <;> omega
  rise a hi hj := by
    have := h a.src a.dst (Nat.zero_lt_of_lt a.copy.isLt) hi hj
    split <;> split <;> omega

variable {H : Hub A} {x : Point A} {a b i : Int}

def Hit (H : Hub A) (x : Point A) (i : Int) := (x.word i).src = H.vertex

instance (H : Hub A) (x : Point A) (i : Int) : Decidable (H.Hit x i) := by
  unfold Hit
  infer_instance

structure Gap (H : Hub A) (x : Point A) (a : Int) (n : Nat) : Prop where
  pos : 0 < n
  first : H.Hit x a
  last : H.Hit x (a+n)
  inside : ∀ j : Int, a < j → j < a+n → ¬ H.Hit x j

theorem hit_interval (H : Hub A) (x : Point A) (a : Int) :
    ∃ i : Int, a ≤ i ∧ i < a+d ∧ H.Hit x i := by
  apply Classical.byContradiction
  intro no
  have hd := H.vertex.isLt
  have absent (k : Nat) (hk : k < d) : ¬ H.Hit x (a+k) :=
    fun h => no ⟨_,by omega,by omega,h⟩
  have up (k : Nat) (hk : k < d) : k ≤ H.rank (x.word (a+k)).src := by
    induction k with
    | zero => omega
    | succ k ih =>
      have eq : (x.word (a+k)).dst = (x.word (a+↑(k+1:Nat))).src := by
        rw [x.next, Int.natCast_succ, Int.add_assoc]
      have r := H.rise (x.word (a+k)) (absent k (by omega)) (by
        rw [eq]
        exact absent _ hk)
      rw [eq] at r
      exact Nat.le_trans (Nat.succ_le_succ (ih (by omega))) r
  exact Nat.not_lt_of_le (up (d-1) (by omega)) (H.below _ (absent _ (by omega)))

theorem Gap.bound (g : H.Gap x a n) : n ≤ d := by
  obtain ⟨j,hj,hk,hit⟩ := H.hit_interval x (a+1)
  exact Nat.le_of_not_gt fun lt => g.inside j (by omega) (by omega) hit

private theorem least_nat (P : Nat → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  obtain ⟨k,hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : ∃ j, j < k ∧ P j
    · obtain ⟨j,hj,hp⟩ := small
      exact ih j hj hp
    · exact ⟨k,hk,fun j hp => Nat.le_of_not_gt fun hj => small ⟨j,hj,hp⟩⟩

theorem cover (H : Hub A) (x : Point A) (i : Int) :
    ∃ a : Int, ∃ n : Nat, H.Gap x a n ∧ a ≤ i ∧ i < a+n := by
  obtain ⟨l,hl,minl⟩ := least_nat (fun k : Nat => H.Hit x (i-k)) (by
    obtain ⟨j,_,hj,h⟩ := H.hit_interval x (i-d+1)
    exact ⟨(i-j).toNat,by dsimp only; rwa [show i - ↑(i-j).toNat = j by omega]⟩)
  obtain ⟨r,hr,minr⟩ := least_nat (fun k : Nat => H.Hit x (i+1+k)) (by
    obtain ⟨j,hj,_,h⟩ := H.hit_interval x (i+1)
    exact ⟨(j-(i+1)).toNat,by dsimp only; rwa [show i+1+↑(j-(i+1)).toNat = j by omega]⟩)
  refine ⟨i-l,l+1+r,⟨by omega,hl,?_,?_⟩,by omega,by omega⟩
  · rwa [show i-l+↑(l+1+r:Nat) = i+1+r by omega]
  · intro j low high hit
    by_cases left : j ≤ i
    · have := minl (i-j).toNat (by rwa [show i-↑(i-j).toNat = j by omega])
      omega
    · have := minr (j-(i+1)).toNat (by rwa [show i+1+↑(j-(i+1)).toNat = j by omega])
      omega

theorem Gap.unique (g : H.Gap x a n) (h : H.Gap x b m)
    (lo : a ≤ i) (hi : i < a+n) (lo' : b ≤ i) (hi' : i < b+m) : a = b ∧ n = m := by
  have ab : a = b := by
    by_cases lt : a < b
    · exact (g.inside b lt (by omega) h.first).elim
    by_cases gt : b < a
    · exact (h.inside a gt (by omega) g.first).elim
    omega
  refine ⟨ab,?_⟩
  have := g.pos
  have := h.pos
  by_cases lt : n < m
  · exact (h.inside _ (by omega) (by omega) g.last).elim
  by_cases gt : m < n
  · exact (g.inside _ (by omega) (by omega) h.last).elim
  omega

/-- A based closed word, with the terminal occurrence of the hub excluded
from the test on the first n symbols. -/
def First (H : Hub A) (n : Nat) (x : Point A) : Prop :=
  0 < n ∧ x.shift n = x ∧ H.Hit x 0 ∧ ∀ k : Fin n, 0 < k.val → ¬ H.Hit x k.val

abbrev Return (H : Hub A) (n : Nat) := {x : Point A // H.First n x}

theorem First.gap (h : H.First n x) : H.Gap x 0 n := by
  refine ⟨h.1,h.2.2.1,?_,?_⟩
  · have eq := congrArg (fun y : Point A => y.word 0) h.2.1
    simp [Point.shift] at eq
    simpa [Hit,eq] using h.2.2.1
  · intro j lo hi
    have p := h.2.2.2 ⟨j.toNat,by omega⟩ (by simp; omega)
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j)] using p

def Gap.walk (g : H.Gap x a n) : Walk A H.vertex H.vertex n where
  edge k := x.word (a+k)
  start := by simpa [Hit] using g.first
  stop := g.last
  next k _ := by rw [x.next,Int.natCast_succ,Int.add_assoc]

theorem Gap.read (g : H.Gap x a n) (j : Int) (lo : 0 ≤ j) (hi : j < n) :
    (g.walk.repeatPoint g.pos).word j = x.word (a+j) := by
  have eq := g.walk.symbol g.pos j.toNat (by omega)
  simpa only [walk,Int.toNat_of_nonneg lo] using eq

def Gap.segment (g : H.Gap x a n) : H.Return n := by
  refine ⟨g.walk.repeatPoint g.pos,g.pos,g.walk.shift_repeat _,?_,?_⟩
  · simpa only [Hit,g.read 0 (by omega) (by have := g.pos; omega),Int.add_zero] using g.first
  · intro k hk
    unfold Hit
    rw [g.read _ (by omega) (by omega)]
    exact g.inside _ (by omega) (by omega)

theorem Gap.symbol (g : H.Gap x a n) (j : Int) (lo : 0 ≤ j) (hi : j < n) :
    g.segment.val.word j = x.word (a+j) := g.read j lo hi

theorem return_eq {u v : H.Return n}
    (h : ∀ j : Int, 0 ≤ j → j < n → u.val.word j = v.val.word j) : u = v :=
  Subtype.ext (window_eq u.property.1 u.property.2.1 v.property.2.1
    (fun k => h k.val (by omega) (by omega)))

theorem segment_zero (u : H.Return n) : u.property.gap.segment = u := by
  apply return_eq
  intro j lo hi
  rw [Gap.symbol _ _ lo hi,Int.zero_add]

end Hub
end SFTDimension

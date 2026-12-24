import SFTDimension.MissingDecision

/-!
# Computing the least cutoff for a primitive edge shift

PeriodBound supplies a uniform bound. The arithmetic array of MissingCounts
then determines the complete list of missing positive least periods and
the smallest valid bound. A primitive one-vertex shift with no choice of
edge is exceptional. In that case no finite bound exists, and the algorithm
returns none. A bound of zero means every positive least period occurs.
-/
namespace SFTDimension.MissingPeriod

open Bipartite PeriodBound OrbitCount
variable {d n m : Nat} {A : Mat d d}

/-- For a primitive matrix this excludes exactly the singleton shift. -/
def hasCutoff (A : Mat d d) : Bool :=
  decide (1 < d) || (List.finRange d).any (fun i => decide (1 < mult A i i))

theorem uniform_cutoff (h : Primitive A) (yes : hasCutoff A = true) :
    Cutoff (count A) (d*(d-1)) := by
  by_cases hd : 1 < d
  · exact PeriodBound.cutoff h hd (covers A)
  have := h.1
  have one : d = 1 := by omega
  subst d
  have two : 1 < mult A 0 0 := by
    simpa [hasCutoff,List.finRange_succ] using yes
  exact one_supply h two

/-- Failure of the preliminary test rules out every least period above one. -/
theorem singleton_missing (no : hasCutoff A = false) (hn : 1 < n) :
    ¬ ∃ x : Point A, Least x n := by
  have dim : d ≤ 1 := by
    by_cases large : 1 < d
    · simp [hasCutoff,large] at no
    · omega
  have small (i : Fin d) : mult A i i ≤ 1 := by
    apply Nat.le_of_not_gt
    intro big
    have yes : hasCutoff A = true := by
      rw [hasCutoff,Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨i,List.mem_finRange i,decide_eq_true big⟩)
    rw [yes] at no
    contradiction
  have same (a b : Arrow A) : a = b := by
    obtain ⟨i,k,r⟩ := a
    obtain ⟨s,t,q⟩ := b
    have e₁ : k = i := by omega
    have e₂ : s = i := by omega
    have e₃ : t = i := by omega
    subst k s t
    have := small i
    rw [show r = q by omega]
  rintro ⟨x,hx⟩
  apply hx.2.2 1 (by decide) hn
  exact Point.ext (funext fun _ => same _ _)

/-- The finite list is exact whenever hasCutoff succeeds. We compute the
array once and use index zero only as padding. -/
def gaps (A : Mat d d) : List Nat :=
  let cs := arithmeticCounts A
  (List.range cs.length).filter (fun j => decide (0 < j ∧ cs[j]? = some 0))

theorem gaps_nodup (A : Mat d d) : (gaps A).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem gaps_spec (A : Mat d d) (n : Nat) :
    n ∈ gaps A ↔ 0 < n ∧ n ≤ d*(d-1) ∧ count A n = 0 := by
  simp only [gaps,arithmeticCounts_eq,counts,List.mem_filter,List.mem_range,
    List.length_map,List.length_range,decide_eq_true_iff]
  by_cases le : n ≤ d*(d-1)
  · simp [le,Nat.lt_succ_of_le le]
  · have far : ¬ n < d*(d-1)+1 := by omega
    simp [le,far]

theorem mem_gaps (h : Primitive A) (yes : hasCutoff A = true) (n : Nat) :
    n ∈ gaps A ↔ 0 < n ∧ ¬ ∃ x : Point A, Least x n := by
  rw [gaps_spec,← positive_iff]
  by_cases le : n ≤ d*(d-1)
  · simp [le]
  · have pos := uniform_cutoff h yes n (by omega)
    simp [le,pos]

/-- Any predicate on all missing positive least periods can be checked on
the explicit array, including predicates that refer to the index itself. -/
theorem all_gaps_iff (h : Primitive A) (yes : hasCutoff A = true) (p : Nat → Bool) :
    (gaps A).all p = true ↔
      ∀ n, 0 < n → (¬ ∃ x : Point A, Least x n) → p n = true := by
  simp only [List.all_eq_true,mem_gaps h yes,and_imp]

private def largest : List Nat → Nat
  | [] => 0
  | i :: is => max i (largest is)

private theorem largest_le (xs : List Nat) (N : Nat) :
    largest xs ≤ N ↔ ∀ i ∈ xs, i ≤ N := by
  induction xs with
  | nil => simp [largest]
  | cons i xs ih => rw [largest,Nat.max_le,List.forall_mem_cons,ih]

/-- Smallest upper bound on the missing periods, with zero for an empty
list and none for infinitely many gaps. -/
def leastCutoff (A : Mat d d) : Option Nat :=
  if hasCutoff A then some (largest (gaps A)) else none

theorem leastCutoff_le (out : leastCutoff A = some m) : m ≤ d*(d-1) := by
  unfold leastCutoff at out
  split at out
  · rw [← Option.some.inj out,largest_le]
    exact fun i hi => ((gaps_spec A i).mp hi).2.1
  · contradiction

/-- One computation gives a decision for every proposed cutoff. -/
theorem leastCutoff_spec (h : Primitive A) (N : Nat) :
    (∃ m, leastCutoff A = some m ∧ m ≤ N) ↔ Cutoff (count A) N := by
  unfold leastCutoff
  by_cases yes : hasCutoff A = true
  · rw [if_pos yes]
    constructor
    · rintro ⟨m,eq,le⟩ i hi
      have bound := (largest_le (gaps A) N).mp ((Option.some.inj eq).symm ▸ le)
      apply Nat.pos_of_ne_zero
      intro hz
      have mem := (mem_gaps h yes i).mpr ⟨by omega,by rw [← positive_iff,hz]; omega⟩
      exact Nat.not_le.mpr hi (bound i mem)
    · intro cut
      refine ⟨_,rfl,(largest_le _ _).mpr ?_⟩
      intro i hi
      have zero := ((gaps_spec A i).mp hi).2.2
      exact Nat.le_of_not_gt fun lt => Nat.ne_of_gt (cut i lt) zero
  · rw [if_neg yes]
    constructor
    · rintro ⟨_,eq,_⟩
      contradiction
    · intro cut
      exact (singleton_missing (Bool.eq_false_iff.mpr yes) (by omega : 1 < N+2)
        (positive_iff.mp (cut (N+2) (by omega)))).elim

theorem leastCutoff_none (h : Primitive A) :
    leastCutoff A = none ↔ ¬ ∃ N, Cutoff (count A) N := by
  constructor
  · rintro none ⟨N,cut⟩
    obtain ⟨_,eq,_⟩ := (leastCutoff_spec h N).mpr cut
    rw [none] at eq
    contradiction
  · intro no
    cases out : leastCutoff A with
    | none => rfl
    | some m => exact (no ⟨m,(leastCutoff_spec h m).mp ⟨m,out,Nat.le_refl _⟩⟩).elim

/-- This finite test also covers the exceptional singleton shift. -/
def allAfter (A : Mat d d) (N : Nat) : Bool :=
  match leastCutoff A with
  | none => false
  | some m => decide (m ≤ N)

theorem allAfter_iff (h : Primitive A) (N : Nat) :
    allAfter A N = true ↔ ∀ n, N < n → ∃ x : Point A, Least x n := by
  simp only [← positive_iff]
  change allAfter A N = true ↔ Cutoff (count A) N
  rw [← leastCutoff_spec h]
  cases out : leastCutoff A <;> simp [allAfter,out]

end SFTDimension.MissingPeriod

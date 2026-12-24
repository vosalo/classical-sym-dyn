import SFTDimension.MissingShort
import SFTDimension.StageCost
import SFTDimension.OrbitCost

/-!
# From matrix entries to the finite periodic tests

For a primitive matrix of order at least two the arithmetic array decides
gaps at arbitrary positive indices. Given a list of simultaneous character
cosets it decides feasibility for a single common word in one of them.
The cosets are input data. No assertion identifying them with an image
of dimension isomorphisms is used or inferred.

We also bound the bit lengths of the powers and traces through the cutoff.
-/
namespace SFTDimension.MissingPeriod

open Bipartite PeriodBound OrbitCount
variable {d n j N : Nat} {A : Mat d d}

/-- Entries omitted from the finite array are present by the cutoff. -/
def gapTest (A : Mat d d) (j : Nat) : Bool :=
  decide (0 < j ∧ (arithmeticCounts A)[j]? = some 0)

theorem gapTest_iff (h : Primitive A) (hd : 1 < d) (j : Nat) :
    gapTest A j = true ↔ 0 < j ∧ ¬ ∃ x : Point A, Least x j := by
  rw [gapTest,decide_eq_true_iff,arithmeticCounts_eq,← positive_iff]
  by_cases le : j ≤ d*(d-1)
  · simp [counts,List.getElem?_range (Nat.lt_succ_of_le le)]
  · have pos := PeriodBound.cutoff h hd (covers A) j (by omega)
    simp [counts,List.getElem?_eq_none (by simp; omega :
      ((List.range (d*(d-1)+1)).map (count A)).length ≤ j),pos]

/-- Short points for an even gap. The absence of a result means the
specified index is not a positive even gap. -/
def shortAtGap (A : Mat d d) (j : Nat) : Option (List (Point A)) :=
  if gapTest A j && decide (2 ∣ j) then some (shortPoints A j) else none

theorem shortAtGap_spec (h : Primitive A) (hd : 1 < d) (j : Nat) :
    (shortAtGap A j).isSome = true ↔ 0 < j ∧ 2 ∣ j ∧ ¬ ∃ x : Point A, Least x j := by
  unfold shortAtGap
  simp [Bool.and_eq_true,gapTest_iff h hd,and_comm,and_left_comm]

theorem shortAtGap_result (h : Primitive A) (hd : 1 < d) {xs : List (Point A)}
    (out : shortAtGap A j = some xs) :
    xs.Nodup ∧ xs.length ≤ d ∧
      ∀ x, x ∈ xs ↔ ∃ a : Nat, 0 < a ∧ 2^a ∣ j ∧ Least x (j/2^a) := by
  have yes : (shortAtGap A j).isSome = true := by rw [out]; rfl
  obtain ⟨hj,even,miss⟩ := (shortAtGap_spec h hd _).mp yes
  unfold shortAtGap at out
  split at out
  · have eq := Option.some.inj out
    rw [← eq]
    exact ⟨shortPoints_nodup miss hj even,shortPoints_size miss hj even,
      mem_shortPoints miss hj even⟩
  · contradiction

/-- Arithmetic input and a finite list of character cosets. -/
def search (A : Mat d d) (cs : List FiniteImage.Coset) : Bool :=
  StageCost.run (arithmeticCounts A) cs

theorem search_iff (h : Primitive A) (hd : 1 < d) (cs : List FiniteImage.Coset) :
    search A cs = true ↔ ∃ C ∈ cs, ∃ w, w ⊆ C.alphabet ∧
      Feasible (count A) (fun i => C.total i w % i) := by
  rw [search,StageCost.run_iff]
  have iff (c : Nat → Nat) :
      Feasible (FiniteImage.table (arithmeticCounts A) cs).supply c ↔ Feasible (count A) c := by
    rw [← test_iff h hd,test]
    exact (check_iff _ c _ (FiniteImage.table (arithmeticCounts A) cs).cutoff).symm
  simp only [iff]

/-! ## Polynomial bounds on the widths of the stored powers -/

private theorem one_le_sum {α : Type} (xs : List α) (f : α → Nat) (a : α) (ha : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := ih ha
      omega

private theorem dot_le {α : Type} (xs : List α) (f g : α → Nat) (B : Nat)
    (bound : ∀ i, g i ≤ B) :
    (xs.map (fun i => f i * g i)).sum ≤ (xs.map f).sum * B := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bound i)) ih

theorem power_bound (size : OrbitCost.bits A ≤ N) (n : Nat) (u v : Fin d) :
    mult (A.pow n) u v ≤ 2 ^ (N*n) := by
  induction n generalizing u with
  | zero =>
    simp only [mult,Mat.pow_zero,unitVec,Nat.mul_zero,Nat.pow_zero]
    split <;> decide
  | succ n ih =>
    have total := OrbitCost.alphabet_bound size
    simp only [alphabet,List.length_flatMap,List.length_map,List.length_finRange] at total
    have row : ((List.finRange d).map (fun i => mult A u i)).sum ≤ 2^N :=
      Nat.le_trans (one_le_sum (List.finRange d)
        (fun k => ((List.finRange d).map (fun i => mult A k i)).sum) u (List.mem_finRange _))
        (Nat.le_of_succ_le total)
    rw [← factor,mul_sum,Nat.mul_succ,Nat.add_comm (N*n),Nat.pow_add]
    exact Nat.le_trans (dot_le _ _ _ _ ih) (Nat.mul_le_mul_right _ row)

theorem trace_bound (size : OrbitCost.bits A ≤ N) (n : Nat) :
    trace (A.pow n) ≤ 2 ^ (N+N*n) := by
  have dim := Nat.le_trans (Nat.le_mul_self d) (Nat.le_trans (OrbitCost.dimension A) size)
  have bd : d ≤ 2^N := Nat.le_trans dim (Nat.le_of_lt Nat.lt_two_pow_self)
  have h := dot_le (List.finRange d) (fun _ => 1) (fun i => mult (A.pow n) i i)
    (2^(N*n)) (fun i => power_bound size n i i)
  simp only [Nat.one_mul,List.map_const',List.length_finRange,List.sum_replicate_nat,
    Nat.mul_one] at h
  rw [Nat.pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ bd)

private theorem bits_of_bound {m b : Nat} (h : m ≤ 2^b) : OrbitCost.width m ≤ b+1 := by
  by_cases zero : m = 0
  · simp [OrbitCost.width,zero]
  exact (Nat.log2_lt zero).mpr (Nat.lt_of_le_of_lt h
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

theorem widths (size : OrbitCost.bits A ≤ N) (hn : n ≤ d*(d-1)) :
    (∀ i k, OrbitCost.width (entry A n i k) ≤ N*N+1) ∧
    OrbitCost.width (trace (A.pow n)) ≤ N+N*N+1 ∧
    OrbitCost.width (count A n) ≤ N*N+1 := by
  have le := Nat.mul_le_mul_left N (Nat.le_trans hn (OrbitCost.cutoff size))
  refine ⟨fun i k => ?_,?_,bits_of_bound (OrbitCost.count_bound size hn)⟩
  · rw [entry_eq]
    exact bits_of_bound (Nat.le_trans (power_bound size n i k) (Nat.pow_le_pow_right (by decide) le))
  · exact bits_of_bound (Nat.le_trans (trace_bound size n)
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left le N)))

end SFTDimension.MissingPeriod

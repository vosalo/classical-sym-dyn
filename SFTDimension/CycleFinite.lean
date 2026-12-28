import SFTDimension.CycleSort

namespace SFTDimension.CycleFire
open Bipartite Components MissingPeriod OrbitCount LocalCost
variable {d n : Nat} {A : Mat d d}

/-- Only the periodic points have to fit in the list. -/
def FinitePeriodic (A : Mat d d) := ∃ l : List (Point A), ∀ x, PeriodicPoint x → x ∈ l

private theorem length_le {α : Type} {l r : List α} (nd : l.Nodup)
    (sub : ∀ i ∈ l, i ∈ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have m := sub i List.mem_cons_self
    have z := ih (r:=r.erase i) b (fun j u => (List.mem_erase_of_ne
      (show j ≠ i by rintro rfl; contradiction)).mpr (sub j (List.mem_cons_of_mem _ u)))
    rw [List.length_erase_of_mem m] at z
    have := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

private theorem maximum (f : Nat → Nat) (c : Nat) (b : ∀ k, 0 < k → f k ≤ c) :
    ∃ k, 0 < k ∧ ∀ j, 0 < j → f j ≤ f k := by
  induction c with
  | zero => exact ⟨1,by decide,fun j p => Nat.le_trans (b j p) (Nat.zero_le _)⟩
  | succ c ih =>
    by_cases h : ∃ k, 0 < k ∧ f k = c+1
    · obtain ⟨k,p,e⟩ := h
      exact ⟨k,p,by rw [e]; exact b⟩
    exact ih fun j p => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (b j p) (fun e => h ⟨j,p,e⟩))

theorem multiple {x : Point A} (h : x.shift n = x) (t : Nat) :
    x.shift ((n*t : Nat) : Int) = x := by
  induction t with
  | zero => simp [shift_zero]
  | succ t ih => rw [Nat.mul_succ,Int.natCast_add,←shift_add,ih,h]

theorem finite_iff (A : Mat d d) : FinitePeriodic A ↔ Bounded A := by
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l.length,?_⟩
    intro k p
    obtain ⟨s,a,b,c⟩ := trace_count A p
    rw [←c]
    exact length_le a fun i m => h i ⟨k,p,(b i).mp m⟩
  · rintro ⟨c,b⟩
    obtain ⟨k,hk,h⟩ := maximum (fun j => trace (A.pow j)) c b
    obtain ⟨l,a,t,r⟩ := trace_count A hk
    refine ⟨l,?_⟩
    rintro x ⟨j,hj,e⟩
    apply Classical.byContradiction
    intro miss
    obtain ⟨s,_,m,w⟩ := trace_count A (Nat.mul_pos hk hj)
    have z := length_le (r:=s) (List.nodup_cons.mpr (And.intro miss a)) (by
      intro y u
      apply (m y).mpr
      rcases List.mem_cons.mp u with rfl|v
      · rw [Nat.mul_comm]; exact multiple e k
      · exact multiple ((t y).mp v) j)
    rw [List.length_cons,r,w] at z
    exact Nat.not_lt_of_ge (h _ (Nat.mul_pos hk hj)) z

theorem dvd_fact {m : Nat} (le : d ≤ m) (k : Nat) (p : 0 < k) (s : k ≤ d) :
    k ∣ fact m := by
  apply Nat.dvd_trans _ (fact_dvd (Nat.le_trans s le))
  cases k with
  | zero => omega
  | succ => exact Nat.dvd_mul_right _ _

theorem guard {m : Nat} (le : d ≤ m) (A : Mat d d) :
    (prepare (fact m) A).isSome ↔ FinitePeriodic A := by
  rw [prepare_iff,finite_iff]
  exact ⟨bounded_presented (fact_pos _),fun b => presented b (fact_pos _) (dvd_fact le)⟩

variable {e : Nat} {B : Mat e e}
theorem pull (U : Iso A B) (h : FinitePeriodic B) : FinitePeriodic A :=
  (finite_iff A).mpr (bounded_pull U ((finite_iff B).mp h))

#print axioms guard
end SFTDimension.CycleFire

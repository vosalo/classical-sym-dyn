import SFTDimension.HubMachine

/-!
## Removing a time promise on the reduction

Every configuration of a deterministic b-bit machine occurs, if ever,
before time 2^b. Hence the graph reduction also works with unbounded
acceptance, provided the yes bit is absorbing. Rejection need not halt.
-/
namespace SFTDimension.Hub.Machine
variable {b : Nat} (M : Machine b)

private theorem fit {α : Type} [DecidableEq α] (f : Nat → α) (l : List α)
    (n : Nat) (all : ∀ i, i < n → f i ∈ l)
    (diff : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := all n (by omega)
    have h := ih (l.erase (f n))
      (fun i hi => (List.mem_erase_of_ne (diff i n hi (by omega))).mpr (all i (by omega)))
      (fun i j hij hj => diff i j hij (by omega))
    rw [List.length_erase_of_mem hn] at h
    have := List.length_pos_of_mem hn
    omega

theorem repeated : ∃ i j, i < j ∧ j ≤ 2^b ∧ M.run i = M.run j := by
  apply Classical.byContradiction
  intro no
  have h := fit M.run (List.finRange (2^b)) (2^b+1)
    (fun _ _ => List.mem_finRange _)
    (fun i j ij hj eq => no ⟨i,j,ij,by omega,eq⟩)
  simp at h
  omega

theorem later {i j : Nat} (h : M.run i = M.run j) (k : Nat) :
    M.run (i+k) = M.run (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.add_succ,Nat.add_succ,run,run,ih]

theorem early (n : Nat) : ∃ i, i < 2^b ∧ M.run i = M.run n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 2^b
    · exact ⟨_,small,rfl⟩
    obtain ⟨i,j,ij,hj,h⟩ := M.repeated
    have he := M.later h (n-j)
    rw [Nat.add_sub_of_le (by omega : j ≤ n)] at he
    obtain ⟨k,hk,hk'⟩ := ih (i+(n-j)) (by omega)
    exact ⟨k,hk,hk'.trans he⟩

def Absorbing : Prop := ∀ x, M.accept x = true → M.accept (M.next x) = true

theorem acceptance (h : M.Absorbing) : M.accepts = true ↔ ∃ n, M.accept (M.run n) = true := by
  refine ⟨fun ha => ⟨2^b,ha⟩,?_⟩
  rintro ⟨n,hn⟩
  obtain ⟨i,hi,he⟩ := M.early n
  have later : ∀ k, M.accept (M.run (i+k)) = true := by
    intro k
    induction k with
    | zero => simpa [he] using hn
    | succ k ih =>
      rw [Nat.add_succ,run]
      exact h _ ih
  have := later (2^b-i)
  rwa [Nat.add_sub_of_le (Nat.le_of_lt hi)] at this

theorem conjugate_iff_eventual (h : M.Absorbing) :
    Topology.Conjugate (M.dag.graph false) (M.dag.graph true) ↔
      ∃ n, M.accept (M.run n) = true := M.conjugate_iff.trans (M.acceptance h)

/-- A recognition machine can always be made absorbing at the same width.
One extra multiplexer and one call to the output test implement its transition. -/
def latch : Machine b where
  start := M.start
  next x := if M.accept x then x else M.next x
  accept := M.accept

theorem latch_absorbing : M.latch.Absorbing := by
  intro x hx
  change M.accept x = true at hx
  simp [latch,hx]

theorem latch_early (n : Nat) (no : ∀ i, i < n → M.accept (M.run i) = false) :
    M.latch.run n = M.run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (fun i hi => no i (by omega))]
    simp [latch,no n (by omega)]

theorem latch_accepts : M.latch.accepts = true ↔ ∃ n, M.accept (M.run n) = true := by
  rw [M.latch.acceptance M.latch_absorbing]
  constructor
  · rintro ⟨n,h⟩
    apply Classical.byContradiction
    intro no
    have e (i : Nat) : M.accept (M.run i) = false := by
      cases hi : M.accept (M.run i) with
      | false => rfl
      | true => exact (no ⟨i,hi⟩).elim
    rw [M.latch_early n (fun i _ => e i)] at h
    exact Bool.false_ne_true ((e n).symm.trans h)
  · rintro ⟨n,h⟩
    apply Classical.byContradiction
    intro no
    have e (i : Nat) : M.accept (M.run i) = false := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        cases hi : M.accept (M.run i) with
        | false => rfl
        | true =>
          exact (no ⟨i,by rw [M.latch_early i ih]; exact hi⟩).elim
    exact Bool.false_ne_true ((e n).symm.trans h)

theorem conjugate_iff_reaches :
    Topology.Conjugate (M.latch.dag.graph false) (M.latch.dag.graph true) ↔
      ∃ n, M.accept (M.run n) = true := M.latch.conjugate_iff.trans M.latch_accepts

/-- Only the visited configurations must be simulated. The source machine
may have an infinite configuration type. No halting clock is required. -/
theorem conjugate_iff_simulates {X : Type} (x : Nat → X) (code : X → Fin (2^b))
    (yes : X → Prop) (start : M.start = code (x 0))
    (step : ∀ n, M.next (code (x n)) = code (x (n+1)))
    (observe : ∀ n, M.accept (code (x n)) = true ↔ yes (x n)) :
    Topology.Conjugate (M.latch.dag.graph false) (M.latch.dag.graph true) ↔
      ∃ n, yes (x n) := by
  have invariant (n) : M.run n = code (x n) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [run,ih,step]
  rw [M.conjugate_iff_reaches]
  exact exists_congr fun n => by rw [invariant,observe]

end SFTDimension.Hub.Machine

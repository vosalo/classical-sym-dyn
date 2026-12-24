import SFTDimension.HubSuccinct

/-!
## Deciding the syntax and the graph promises before comparison

The input here is a typed pair of word expressions with a shared order,
address width and marked vertex. Header and literal widths are checked
before the first adjacency query. Once they pass, two nested countdowns
check the entry conditions without forming either adjacency matrix.
-/

namespace SFTDimension.Hub.Succinct.Promise
open Bipartite Circuit.Machine

/-- Single pass over the read-only instruction stream. -/
def literals (L : Nat) : List Instr → Bool
  | [] => true
  | .num k :: tail => if k < L then literals L tail else false
  | _ :: tail => literals L tail

theorem literals_iff (L : Nat) (p : List Instr) :
    literals L p = true ↔ ∀ a ∈ p, Instr.fits L a := by
  induction p with
  | nil => simp [literals]
  | cons a p ih =>
    cases a <;> simp [literals,Instr.fits,ih] <;> grind

theorem literal_code (L : Nat) (C : Circuit) :
    literals L (code C) = true ↔ C.fits L := by
  rw [literals_iff]
  induction C <;>
    simp only [code,List.forall_mem_append,List.forall_mem_singleton,Instr.fits,Circuit.fits] at *
  all_goals grind

def ready (X : Instance) : Bool :=
  decide (0 < X.b) && decide (X.d ≤ 2^X.b) &&
    literals (2^X.b) (code X.first) && literals (2^X.b) (code X.second)

theorem ready_iff (X : Instance) :
    ready X = true ↔ 0 < X.b ∧ X.d ≤ 2^X.b ∧ X.first.fits (2^X.b) ∧ X.second.fits (2^X.b) := by
  simp [ready,literal_code,and_assoc]

theorem reads_ready {X : Instance} (ok : ready X = true) :
    X.d ≤ 2^X.b ∧ VM.Reads X.b X.d X.first ∧ VM.Reads X.b X.d X.second := by
  obtain ⟨hb,hd,hf,hg⟩ := (ready_iff X).mp ok
  exact ⟨hd,VM.reads hb hd hf,VM.reads hb hd hg⟩

/-- Boolean condition on one directed edge, including the loop at the hub. -/
def check (v i j x : Nat) : Bool :=
  decide (x ≤ 1) && (if i = v ∨ j = v then decide (0 < x)
    else decide (x = 0 ∨ i < j))

theorem check_iff (v i j x : Nat) :
    check v i j x = true ↔ x ≤ 1 ∧
      (i = v ∨ j = v → 0 < x) ∧ (0 < x → i ≠ v → j ≠ v → i < j) := by
  unfold check
  split <;> simp <;> omega

theorem ordered_iff {d b : Nat} {C : Circuit} (v : Fin d) (r : VM.Reads b d C) :
    (∀ i j : Fin d, check v.val i.val j.val (VM.query C i.val j.val) = true) ↔
      Ordered v (graph d C) := by
  have eq (i j : Fin d) :
      check v.val i.val j.val (VM.query C i.val j.val) = true ↔
      mult (graph d C) i j ≤ 1 ∧
        (i = v ∨ j = v → 0 < mult (graph d C) i j) ∧
        (0 < mult (graph d C) i j → i ≠ v → j ≠ v → i.val < j.val) := by
    rw [check_iff,(r.2.2 i j).1,presents d C i j]
    simp only [Ne,Fin.ext_iff]
  simp only [eq]
  constructor
  · intro h
    exact ⟨fun i j => (h i j).1,
      fun i => ⟨(h i v).2.1 (.inr rfl),(h v i).2.1 (.inl rfl)⟩,
      fun i j => (h i j).2.2⟩
  · rintro ⟨h,hh,o⟩ i j
    refine ⟨h i j,?_,o i j⟩
    rintro (rfl | rfl)
    · exact (hh j).2
    · exact (hh i).1

/-- A tail-recursive bounded universal quantifier. -/
def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => if f k then every f k else false

theorem every_iff (f : Nat → Bool) (n : Nat) :
    every f n = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every]
    by_cases h : f n = true
    · rw [if_pos h,ih]
      constructor
      · intro all k hk
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
        · exact h
        · exact all _ lt
      · intro all k hk
        exact all _ (by omega)
    · rw [if_neg h]
      exact iff_of_false (by decide) (fun all => h (all n (by omega)))

def entry (X : Instance) (i j : Nat) :=
  check X.v.val i j (VM.query X.first i j) &&
    check X.v.val i j (VM.query X.second i j)

def rows (X : Instance) :=
  every (fun i => every (entry X i) X.d) X.d

theorem rows_iff {X : Instance} (r : ready X = true) :
    rows X = true ↔ Ordered X.v (graph X.d X.first) ∧ Ordered X.v (graph X.d X.second) := by
  obtain ⟨_,f,g⟩ := reads_ready r
  rw [←ordered_iff X.v f,←ordered_iff X.v g]
  simp only [rows,every_iff,entry,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun i j => (h _ i.isLt _ j.isLt).1,fun i j => (h _ i.isLt _ j.isLt).2⟩
  · rintro ⟨u,v⟩ i hi j hj
    exact ⟨u ⟨i,hi⟩ ⟨j,hj⟩,v ⟨i,hi⟩ ⟨j,hj⟩⟩

def valid (X : Instance) := if ready X then rows X else false

theorem valid_iff (X : Instance) : valid X = true ↔ X.Valid := by
  unfold valid Instance.Valid
  split
  next r =>
    rw [rows_iff r]
    obtain ⟨hb,hd,hf,hg⟩ := (ready_iff X).mp r
    simp [hb,hd,hf,hg]
  next r =>
    rw [ready_iff] at r
    exact iff_of_false (by decide) (fun x => r ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩)

/-- Small-step proof for the countdown. The predicate P specifies the
resource guarantee for one call of the test. The loop retains just its
counter. Failure stops before any further calls. -/
inductive Traversal (w : Nat) (P : Nat → Prop) (f : Nat → Bool) : Nat → Bool → Prop
  | empty : Traversal w P f 0 true
  | fail {k} : k+1 ≤ 2^w → P k → f k = false → Traversal w P f (k+1) false
  | next {k z} : k+1 ≤ 2^w → P k → f k = true → Traversal w P f k z →
      Traversal w P f (k+1) z

theorem traversal {w n : Nat} {P : Nat → Prop} (f : Nat → Bool) (bound : n ≤ 2^w)
    (prop : ∀ i, i < n → P i) : Traversal w P f n (every f n) := by
  induction n with
  | zero => exact .empty
  | succ k ih =>
    rw [every]
    cases h : f k with
    | false => exact .fail bound (prop k (by omega)) h
    | true => exact .next bound (prop k (by omega)) h (ih (by omega) (fun i hi => prop i (by omega)))

def SafeAt (X : Instance) (i j : Nat) : Prop :=
  i < X.d ∧ j < X.d ∧
  (∀ t, Safe (2^X.b) X.first.nodes (((code X.first).take t).foldl step ⟨i,j,[]⟩)) ∧
  (∀ t, Safe (2^X.b) X.second.nodes (((code X.second).take t).foldl step ⟨i,j,[]⟩))

def Preflight (X : Instance) : Prop :=
  (code X.first).length ≤ 2*X.first.nodes ∧ (code X.second).length ≤ 2*X.second.nodes ∧
  (ready X = true →
    VM.Reads X.b X.d X.first ∧ VM.Reads X.b X.d X.second ∧
    Traversal X.b (fun i => Traversal X.b (SafeAt X i) (entry X i) X.d (every (entry X i) X.d))
      (fun i => every (entry X i) X.d) X.d (rows X))

theorem preflight (X : Instance) : Preflight X := by
  refine ⟨length _,length _,?_⟩
  intro r
  obtain ⟨hd,hf,hg⟩ := reads_ready r
  refine ⟨hf,hg,traversal _ hd ?_⟩
  intro i hi
  refine traversal _ hd ?_
  intro j hj
  exact ⟨hi,hj,(hf.2.2 ⟨i,hi⟩ ⟨j,hj⟩).2,(hg.2.2 ⟨i,hi⟩ ⟨j,hj⟩).2⟩

/-- On failure the comparison stage starts in the rejecting terminal state. -/
def start (X : Instance) : Scan.State X.d X.d :=
  if valid X then Scan.start X.input else .done false

def run (X : Instance) (t : Nat) := Scan.iterate X.input (start X) t

theorem reject {X : Instance} (h : ¬ X.Valid) (t : Nat) : run X t = .done false := by
  have e : start X = .done false := by rw [start,if_neg (mt (valid_iff X).mp h)]
  exact Scan.persist (I:=X.input) (s:=start X) (n:=0) (z:=false) e t (Nat.zero_le _)

/-- The total language on typed instances. A negative answer is compulsory
on invalid inputs. The first stage needs only two (b+1)-bit counters in
addition to the adjacency subroutine, even if an entry condition fails. -/
theorem decides (X : Instance) :
    Preflight X ∧ (∀ t, Scan.Small X.b (run X t)) ∧
    ∃ n z, (∀ t, n ≤ t → run X t = .done z) ∧ (z = true ↔ X.Valid ∧ X.Yes) := by
  refine ⟨preflight X,?_⟩
  by_cases h : X.Valid
  · have e : start X = Scan.start X.input := by rw [start,if_pos ((valid_iff X).mpr h)]
    simp only [run,e,h,true_and]
    exact (X.upper h).2.2
  · refine ⟨?_,0,false,fun t _ => reject h t,by simp [h]⟩
    intro t
    rw [reject h]
    have := (Modular.Stack.more_bits X.b).2.2
    simp [Scan.Small,Scan.words]
    omega

end SFTDimension.Hub.Succinct.Promise

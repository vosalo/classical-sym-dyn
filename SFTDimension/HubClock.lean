import SFTDimension.HubComplete

/-!
## A total Boolean decider with an explicit clock

The clock is a bound on the number of outer machine transitions.
Each transition uses at most one read-only adjacency query. The code
stops on the first terminal configuration. The list used in the
pigeonhole argument occurs only in proofs.
-/
namespace SFTDimension.Hub.Succinct
open Scan
namespace Clock

def digits (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => 1 + (x + m * digits m xs)

def Fit (m : Nat) (xs : List Nat) := ∀ x ∈ xs, x < m

theorem digits_inj {m : Nat} {xs ys : List Nat} (a : Fit m xs) (b : Fit m ys)
    (e : digits m xs = digits m ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [digits] at * <;> omega
  | cons x xs ih =>
    cases ys with
    | nil => simp [digits] at e
    | cons y ys =>
      have hx := a x (List.mem_cons_self ..)
      have hy := b y (List.mem_cons_self ..)
      rw [digits,digits,Nat.add_left_cancel_iff] at e
      have r := congrArg (· % m) e
      dsimp only at r
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy] at r
      subst y
      have f := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel e)
      rw [ih (fun _ h => a _ (List.mem_cons_of_mem _ h))
        (fun _ h => b _ (List.mem_cons_of_mem _ h)) f]

theorem digits_bound {m : Nat} {xs : List Nat} (a : Fit m xs) :
    digits m xs < (m+1)^xs.length := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    have h := ih (fun _ h => a _ (List.mem_cons_of_mem _ h))
    have hx := a x (List.mem_cons_self ..)
    have h' := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at h'
    rw [digits,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (m+1),Nat.succ_mul]
    omega

def exponent (b : Nat) := (2*b+4)*((b+2)*8+4)
def ticks (b : Nat) := 2^exponent b

variable (X : Instance)
def number (i : Nat) := digits (2^(2*X.b+3)) (words (Promise.run X i))

theorem below (i : Nat) : number X i < ticks X.b := by
  obtain ⟨len,fit⟩ := (Promise.decides X).2.1 i
  refine Nat.lt_of_lt_of_le (digits_bound (m:=2^(2*X.b+3)) fit) ?_
  rw [ticks,exponent,Nat.pow_mul]
  have lt : 2^(2*X.b+3)+1 ≤ 2^(2*X.b+4) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_left lt _)
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) len)

private theorem fit (f : Nat → Nat) (l : List Nat)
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

theorem repeated : ∃ i j, i < j ∧ j ≤ ticks X.b ∧ Promise.run X i = Promise.run X j := by
  apply Classical.byContradiction
  intro no
  have h := fit (number X) (List.range (ticks X.b)) (ticks X.b+1)
    (fun i _ => List.mem_range.mpr (below X i)) (by
      intro i j ij hj e
      have s := (Promise.decides X).2.1
      exact no ⟨i,j,ij,by omega,words_unique (digits_inj (s i).2 (s j).2 e)⟩)
  rw [List.length_range] at h
  omega

theorem earlier (n : Nat) : ∃ i, i < ticks X.b ∧ Promise.run X i = Promise.run X n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < ticks X.b
    · exact ⟨n,small,rfl⟩
    obtain ⟨i,j,ij,hj,h⟩ := repeated X
    obtain ⟨k,hk,hk'⟩ := ih (i+(n-j)) (by omega)
    refine ⟨k,hk,hk'.trans ?_⟩
    unfold Promise.run at *
    rw [iter_add,h,← iter_add,Nat.add_sub_of_le (by omega : j ≤ n)]

theorem enough :
    ∃ z, Promise.run X (ticks X.b) = .done z ∧ (z = true ↔ X.Valid ∧ X.Yes) := by
  obtain ⟨n,z,final,ok⟩ := (Promise.decides X).2.2
  obtain ⟨i,lt,e⟩ := earlier X n
  exact ⟨z,persist (I:=X.input) (s:=Promise.start X) (n:=i) (e.trans (final n (Nat.le_refl _)))
    _ (Nat.le_of_lt lt),ok⟩

end Clock

def answer {d e : Nat} : Scan.State d e → Bool
  | .done z => z
  | _ => false

/-- Tail recursion. The terminal state is absorbing. -/
def execute {d e : Nat} (I : Scan.Input d e) : Nat → State d e → Bool
  | 0, s => answer s
  | k+1, s =>
    match s with
    | .done z => z
    | _ => execute I k (Scan.step I s)

theorem execute_eq {d e : Nat} (I : Scan.Input d e) (k : Nat) (s : State d e) :
    execute I k s = answer (iterate I s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h : iterate I s (k+1) = iterate I (Scan.step I s) k := by
      rw [Nat.add_comm,iter_add]; rfl
    rw [h]
    cases s with
    | done z =>
      have e := persist (I:=I) (s:=.done z) (n:=0) (z:=z) rfl k (Nat.zero_le _)
      rw [execute]
      change z = answer (iterate I (.done z) k)
      rw [e]; rfl
    | _ => simp only [execute]; exact ih _

def decideHub (X : Instance) : Bool :=
  if Promise.valid X then execute X.input (Clock.ticks X.b) (Scan.start X.input)
  else false

theorem decideHub_iff (X : Instance) :
    decideHub X = true ↔ X.Valid ∧ X.Yes := by
  unfold decideHub
  split
  next ok =>
    obtain ⟨z,e,h⟩ := Clock.enough X
    rw [Promise.run,Promise.start,if_pos ok] at e
    rw [execute_eq,e]
    exact h
  next no => exact iff_of_false (by decide) (fun h => no ((Promise.valid_iff X).mpr h.1))

theorem decideHub_strong (X : Instance) (v : X.Valid) :
    decideHub X = true ↔ Strong (graph X.d X.first) (graph X.d X.second) := by
  rw [decideHub_iff,X.strong v,and_iff_right v]

theorem uniform_reduction (L : List Bool → Prop) (h : Tape.PolynomialSpace L) :
    ∃ R : Tape.Recognizer, Reduction L R ∧
      ∀ x, (R.output x).Restricted ∧ (decideHub (R.output x) = true ↔ L x) := by
  obtain ⟨R,f⟩ := lower L h
  refine ⟨R,f,fun x => ⟨R.restricted x,?_⟩⟩
  rw [decideHub_iff,and_iff_right (R.output_valid x)]
  exact (f x).2.2.2.2.2.2.2.1

end SFTDimension.Hub.Succinct

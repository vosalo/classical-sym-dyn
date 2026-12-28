import SFTDimension.ClockConsequences
import SFTDimension.ArithMixLength

/-!
Statement audit in the language of ordinary nonnegative integer arrays.
The raw predicates below use only Nat, Fin, lists, arithmetic and equality.
A chain carries its exact length and one pair of rectangular witnesses
at each successor. In particular there is no transitivity constructor,
no test for being conjugate and no condition on intermediate matrices.
-/
namespace SFTDimension.RawMatrixDecision

abbrev Rect (d e : Nat) := Fin d → Fin e → Nat
variable {d e f n m : Nat}

def mul (R : Rect d e) (S : Rect e f) : Rect d f :=
  fun i j => ((List.finRange e).map fun t => R i t * S t j).sum

def pow (A : Rect d d) : Nat → Rect d d
  | 0 => fun i j => if i = j then 1 else 0
  | k+1 => mul (pow A k) A

def Prim (A : Rect d d) : Prop :=
  0 < d ∧ ∃ k : Nat, 0 < k ∧ ∀ i j, 0 < pow A k i j

inductive Chain : {d e : Nat} → Rect d d → Rect e e → Nat → Prop where
  | nil {d} (A : Rect d d) : Chain A A 0
  | cons {d r e k} (R : Rect d r) (S : Rect r d) {B : Rect e e} :
      Chain (mul S R) B k → Chain (mul R S) B (k+1)

def SSE (A : Rect d d) (B : Rect e e) := ∃ k, Chain A B k

variable {A : Rect d d} {B : Rect e e} {C : Rect f f}

theorem Chain.append (p : Chain A B n) (q : Chain B C m) : Chain A C (n+m) := by
  induction p with
  | nil => simpa using q
  | cons R S _ ih =>
    rw [Nat.succ_add]
    exact .cons R S (ih q)

open Bipartite Signed ClockTrace

theorem read_matrix (R : Rect d e) : mult (matrix R) = R :=
  funext fun i => funext (mult_matrix R i)

theorem write_mult (R : Mat d e) : matrix (mult R) = R :=
  mat_ext (mult_matrix (mult R))

theorem read_mul (R : Mat d e) (S : Mat e f) :
    mult (R.thenM S) = mul (mult R) (mult S) :=
  funext fun i => funext (mul_sum R S i)

theorem write_mul (R : Rect d e) (S : Rect e f) :
    matrix (mul R S) = (matrix R).thenM (matrix S) := by
  apply mat_ext
  rw [read_matrix,read_mul,read_matrix,read_matrix]
  intros
  rfl

theorem read_pow (A : Rect d d) (k : Nat) :
    mult ((matrix A).pow k) = pow A k := by
  induction k with
  | zero =>
    funext i j
    change (unitVec i j).toNat = _
    by_cases h : i = j <;> simp [pow,unitVec,h]
  | succ k ih => rw [Mat.pow,read_mul,ih,read_matrix,pow]

theorem prim_iff (A : Rect d d) : Prim A ↔ Primitive (matrix A) := by
  unfold Prim Primitive
  simp only [← read_pow,← mult_cast,Int.natCast_pos]

theorem Chain.toSteps (p : Chain A B n) : Steps (matrix A) (matrix B) n := by
  induction p with
  | nil => exact .refl _
  | cons R S _ ih =>
    rw [Nat.add_comm]
    exact Steps.trans (.step (matrix R) (matrix S) (write_mul R S).symm (write_mul S R).symm) ih

theorem ofSteps {X : Mat d d} {Y : Mat e e} (s : Steps X Y n) :
    Chain (mult X) (mult Y) n := by
  induction s with
  | refl => exact .nil _
  | step R S a b =>
    rw [← a,← b,read_mul,read_mul]
    exact .cons (mult R) (mult S) (.nil _)
  | trans _ _ h g => exact h.append g

theorem chain_iff : Chain A B n ↔ Steps (matrix A) (matrix B) n :=
  ⟨Chain.toSteps, fun p => by simpa only [read_matrix] using ofSteps p⟩

theorem sse_iff : SSE A B ↔ Strong (matrix A) (matrix B) := by
  refine ⟨fun ⟨_,p⟩ => p.toSteps.strong,fun h => ?_⟩
  have aux {a b : Nat} {X : Mat a a} {Y : Mat b b} (s : Strong X Y) : ∃ k, Steps X Y k := by
    induction s with
    | refl => exact ⟨_,.refl _⟩
    | step R S a b => exact ⟨_,.step R S a b⟩
    | trans _ _ p q =>
      obtain ⟨_,u⟩ := p
      obtain ⟨_,v⟩ := q
      exact ⟨_,u.trans v⟩
  obtain ⟨k,p⟩ := aux h
  exact ⟨k,chain_iff.mpr p⟩

theorem conjugate_iff : Topology.Conjugate (matrix A) (matrix B) ↔ SSE A B :=
  AllSFT.conjugate_iff.trans sse_iff.symm

theorem none_iff (A : Rect d d) (B : Rect e e) :
    matrixRun A B = none ↔ ¬ (Prim A ∧ Prim B) := by
  rw [prim_iff,prim_iff]
  have h := matrix_spec A B
  cases t : matrixRun A B <;> rw [t] at h
  · exact ⟨fun _ => h,fun _ => rfl⟩
  · exact ⟨fun e => by contradiction,fun c => (c ⟨h.1,h.2.1⟩).elim⟩

theorem true_iff (A : Rect d d) (B : Rect e e) :
    matrixRun A B = some true ↔ Prim A ∧ Prim B ∧ SSE A B := by
  rw [prim_iff,prim_iff,sse_iff]
  constructor
  · intro yes
    have h := matrix_spec A B
    rw [yes] at h
    exact ⟨h.1,h.2.1,h.2.2.2.mp rfl⟩
  · rintro ⟨x,y,s⟩
    exact (matrix_decides A B x y).mpr s

theorem false_iff (A : Rect d d) (B : Rect e e) :
    matrixRun A B = some false ↔ Prim A ∧ Prim B ∧ ¬ SSE A B := by
  rw [prim_iff,prim_iff,sse_iff]
  constructor
  · intro no
    have h := matrix_spec A B
    rw [no] at h
    exact ⟨h.1,h.2.1,fun p => Bool.noConfusion (h.2.2.2.mpr p)⟩
  · rintro ⟨x,y,s⟩
    have no := mt (matrix_decides A B x y).mp s
    rw [matrixRun,run_on x y] at no ⊢
    rw [Option.some.injEq] at no ⊢
    exact Bool.eq_false_iff.mpr no

/-- The uniform chain bound specializes to arrays bounded by a raw maximum. -/
def largest (R : Rect d e) : Nat :=
  (0 :: (List.finRange d).flatMap (fun i => (List.finRange e).map (R i))).max (by simp)

theorem largest_eq (R : Rect d e) : largest R = ArithMixReduce.cap (matrix R) := by
  change largest R = largest (mult (matrix R))
  rw [read_matrix]

theorem uniform (x : Prim A) (y : Prim B) {c : Nat} (a : largest A ≤ c) (b : largest B ≤ c) :
    SSE A B ↔ Chain A B (chainBound d e c) := by
  rw [largest_eq] at a b
  rw [← conjugate_iff, chain_iff]
  exact ClockTrace.chain_iff ((prim_iff _).mp x) ((prim_iff _).mp y) a b

def probe (A : Rect d d) (B : Rect e e) (k : Nat) :=
  if ArithMixLength.test k (matrix A) (matrix B) then some k else none

def leastThrough (A : Rect d d) (B : Rect e e) : Nat → Option Nat
  | 0 => probe A B 0
  | k+1 =>
    match leastThrough A B k with
    | none => probe A B (k+1)
    | some j => some j

def Minimal (A : Rect d d) (B : Rect e e) (k : Nat) :=
  Chain A B k ∧ ∀ j, j < k → ¬ Chain A B j

theorem leastThrough_spec (x : Prim A) (n : Nat) :
    match leastThrough A B n with
    | none => ∀ j, j ≤ n → ¬ Chain A B j
    | some k => k ≤ n ∧ Minimal A B k := by
  have next (k : Nat) (prev : ∀ j, j < k → ¬ Chain A B j) :
      match probe A B k with
      | none => ∀ j, j ≤ k → ¬ Chain A B j
      | some r => r ≤ k ∧ Minimal A B r := by
    have test : ArithMixLength.test k (matrix A) (matrix B) = true ↔ Chain A B k :=
      (ArithMixLength.primitive_iff (.inl ((prim_iff _).mp x))).trans chain_iff.symm
    unfold probe
    by_cases t : ArithMixLength.test k (matrix A) (matrix B) = true
    · rw [if_pos t]
      exact ⟨Nat.le_refl _,test.mp t,prev⟩
    · rw [if_neg t]
      intro j le
      by_cases eq : j = k
      · subst j
        exact mt test.mpr t
      · exact prev _ (by omega)
  induction n with
  | zero => exact next 0 (fun j lt => (Nat.not_lt_zero j lt).elim)
  | succ k ih =>
    rw [leastThrough]
    cases e : leastThrough A B k <;> rw [e] at ih
    · exact next (k+1) (fun j lt => ih j (by omega))
    · exact ⟨Nat.le.step ih.1,ih.2⟩

/-- Computes the minimum possible number of elementary nonnegative moves
for primitive inputs of any sizes. Equal arrays may have minimum zero. -/
def minimumLength (A : Rect d d) (B : Rect e e) :=
  leastThrough A B (chainBound d e (max (largest A) (largest B)))

theorem minimumLength_spec (x : Prim A) (y : Prim B) :
    match minimumLength A B with
    | none => ¬ SSE A B
    | some k => Minimal A B k := by
  have ok := uniform x y (Nat.le_max_left (largest A) (largest B)) (Nat.le_max_right _ _)
  have pick := leastThrough_spec (B:=B) x (chainBound d e (max (largest A) (largest B)))
  unfold minimumLength
  cases eq : leastThrough A B _ <;> rw [eq] at pick
  · exact fun h => pick _ (Nat.le_refl _) (ok.mp h)
  · exact pick.2

#print axioms uniform
#print axioms minimumLength_spec
#print axioms prim_iff
#print axioms chain_iff
#print axioms conjugate_iff
#print axioms none_iff
#print axioms true_iff
#print axioms false_iff
end SFTDimension.RawMatrixDecision

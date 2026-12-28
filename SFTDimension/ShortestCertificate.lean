import SFTDimension.RawMatrixDecision

/-! Extract a minimum-length chain as data. The positive branch searches
upwards from zero and never evaluates a global uniform bound. -/
namespace SFTDimension.RawMatrixDecision
open ArithMixLength ArithMixReduce ArithMixMod Signed Bipartite ClockTrace

inductive Certificate : {d e : Nat} → Rect d d → Rect e e → Nat → Type where
  | nil {d} (A : Rect d d) : Certificate A A 0
  | cons {d r e k} (R : Rect d r) (S : Rect r d) {B : Rect e e} :
      Certificate (mul S R) B k → Certificate (mul R S) B (k+1)

variable {d e k : Nat} {A : Rect d d} {B : Rect e e}

theorem Certificate.valid (c : Certificate A B k) : Chain A B k := by
  induction c with
  | nil => exact .nil _
  | cons R S _ ih => exact .cons R S ih

private def pick {α : Type} (l : List α) (f : α → Bool) (h : l.any f = true) :
    {a : α // f a = true} :=
  let q := l.find? f
  have someQ : q.isSome = true := List.find?_isSome.mpr (List.any_eq_true.mp h)
  ⟨q.get someQ,List.find?_some (Option.some_get someQ).symm⟩

private def recover : (k : Nat) → {d e : Nat} → (X : Mat d d) → (Y : Mat e e) →
    directed k X Y = true → Certificate (mult X) (mult Y) k
  | 0,_,_,X,Y,h => by
    rw [directed,equal] at h
    split at h
    next t =>
      subst t
      have q : mult X = mult Y := funext fun i => funext fun j => of_decide_eq_true h i j
      rw [q]
      exact .nil _
    next => contradiction
  | k+1,d,e,X,Y,h => by
    rw [directed] at h
    let r := pick (widths X e k) (fun r => scan X r (fun C => directed k C Y)) h
    let xs := candidates (cap X + 1) d r.val
    let ys := candidates (cap X + 1) r.val d
    let f := fun (R : Mat d r.val) (S : Mat r.val d) => decide (∀ i j, mult (Mat.thenM R S) i j = mult X i j) &&
      directed k (S.thenM R) Y
    let R := pick xs (fun R => ys.any (f R)) r.property
    let S := pick ys (f R.val) R.property
    have q := Bool.and_eq_true _ _ |>.mp S.property
    have eq : mul (mult R.val) (mult S.val) = mult X := by
      rw [←read_mul]
      exact funext fun i => funext fun j => of_decide_eq_true q.1 i j
    have tail := recover k (S.val.thenM R.val) Y q.2
    rw [read_mul] at tail
    rw [←eq]
    exact .cons _ _ tail

structure Shortest (A : Rect d d) (B : Rect e e) where
  length : Nat
  proofData : Certificate A B length
  optimal : ∀ j, Chain A B j → length ≤ j

theorem Shortest.minimal (s : Shortest A B) : Minimal A B s.length :=
  ⟨s.proofData.valid,fun j lt c => Nat.not_lt_of_ge (s.optimal j c) lt⟩

def extract (A : Rect d d) (B : Rect e e) (b : Prim B) (s : SSE A B) : Shortest A B :=
  let f := fun k => directed k (matrix A) (matrix B)
  have ok (k) : f k = true ↔ Chain A B k :=
    (directed_iff (Williams.EdgeNames.edge_realized ((prim_iff _).mp b))).trans chain_iff.symm
  have ex : ∃ k, f k = true := by obtain ⟨k,c⟩ := s; exact ⟨k,(ok k).mpr c⟩
  let k := MinimalRules.least f ex 0 (by intros;omega)
  let c := recover k.val (matrix A) (matrix B) k.property.1
  ⟨k.val,by simpa only [read_matrix] using c,
    fun j t => Nat.le_of_not_gt fun lt => k.property.2 j lt ((ok j).mpr t)⟩

def shortest (A : Rect d d) (B : Rect e e) : Option (Shortest A B) :=
  if yes : matrixRun A B = some true then
    let q := (true_iff A B).mp yes
    some (extract A B q.2.1 q.2.2)
  else none

theorem shortest_iff (A : Rect d d) (B : Rect e e) :
    (shortest A B).isSome = true ↔ Prim A ∧ Prim B ∧ SSE A B := by
  rw [←true_iff]
  unfold shortest
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (by intro t; contradiction) h

theorem shortest_spec (a : Prim A) (b : Prim B) :
    match shortest A B with
    | none => ¬ SSE A B
    | some s => Minimal A B s.length := by
  cases t : shortest A B with
  | some s => exact s.minimal
  | none =>
    intro h
    have eq := (shortest_iff A B).mpr ⟨a,b,h⟩
    rw [t] at eq
    contradiction

#print axioms shortest
#print axioms shortest_spec
#print axioms shortest_iff
end SFTDimension.RawMatrixDecision

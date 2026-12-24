import SFTDimension.HubTapeLanguage

/-!
## A single left-to-right pass for the variable literal

The address of the source depends on the bits of the input. The
computation below uses two accumulators, retaining one power of four
and the value of the prefix read. Neither the tape nor either graph
needs to be enumerated to initialize the variable part of the output.
-/
namespace SFTDimension.Hub.Tape.Start
open Recognizer

def next (s : Nat × Nat) (a : Bool) : Nat × Nat :=
  (if a then 2*s.2 + s.1 else s.1, 4*s.2)

def scan (x : List Bool) := x.foldl next (0,1)

def first (x : List Bool) (k : Nat) : List Bool :=
  (List.range k).map fun i => x[i]?.getD false

theorem first_eq (x : List Bool) {k : Nat} (h : k ≤ x.length) : first x k = x.take k := by
  apply List.ext_getElem
  · simp [first,h]
  · intro i hi _
    have hi' : i < k := by simpa [first] using hi
    simp [first,List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi' h)]

theorem pass (x : List Bool) (k : Nat) (h : k ≤ x.length) :
    scan (x.take k) = (pack (source x) (2*k),2^(2*k)) := by
  rw [← first_eq x h]
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : source x (2*k) = false := by simp [source]
    have o : source x (2*k+1) = x[k]?.getD false := by
      have a : 2*k+1 < 2*x.length := by omega
      have b : (2*k+1)%2 = 1 := by omega
      have c : (2*k+1)/2 = k := by omega
      simp only [source,if_pos a,b,beq_self_eq_true,Bool.true_and,c]
    rw [first,List.range_succ,List.map_append,List.map_singleton,← first,scan,List.foldl_append,
      ← scan,ih (by omega),List.foldl_cons,List.foldl_nil,Nat.mul_succ,pack,o,pack,e]
    rw [Nat.pow_succ,Nat.pow_succ]
    simp [next,Nat.mul_comm]
    omega

theorem pass_end (x : List Bool) :
    scan x = (pack (source x) (2*x.length),2^(2*x.length)) := by
  simpa using pass x x.length (Nat.le_refl _)

theorem bounded (x : List Bool) (k : Nat) :
    (scan (x.take k)).1 < (scan (x.take k)).2 ∧
    (scan (x.take k)).2 ≤ 2^(2*x.length) := by
  rw [pass_end]
  exact ⟨pack_lt _ _, Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (by simp; omega))⟩

def initial (R : Recognizer) (x : List Bool) :=
  let w := R.W x.length
  let s := scan x
  (s.2+s.1)+(R.initial.val*w)*2^w

theorem correct (R : Recognizer) (x : List Bool) :
    initial R x = (R.program x).start.val := by
  rw [initial,R.start_value,pass_end]
  rfl

theorem initial_bound (R : Recognizer) (x : List Bool) :
    initial R x < cap R.q (R.W x.length) := by
  rw [correct]
  exact (R.program x).start.isLt

end SFTDimension.Hub.Tape.Start

/-! Standalone certificate checker. This file needs only Lean's prelude.
Each move stores its two dimensions and two arrays of rows. -/
namespace SFTCertificate

abbrev Table (d e : Nat) := Fin d → Fin e → Nat
structure Square where
  n : Nat
  M : Table n n

instance : DecidableEq Square := fun ⟨d,A⟩ ⟨e,B⟩ => by
  by_cases h : d=e
  · subst e
    exact decidable_of_iff (∀ i j, A i j = B i j)
      ⟨fun p => by rw [show A = B from funext (fun i => funext (p i))],
        fun p => by cases p; intros; rfl⟩
  · exact isFalse (fun eq => h (congrArg Square.n eq))

abbrev Rows (d e : Nat) := Vector (Vector Nat e) d

def read {d e : Nat} (M : Rows d e) : Table d e := fun i j => (M.get i).get j
def pack {d e : Nat} (M : Table d e) : Rows d e := Vector.ofFn fun i => Vector.ofFn (M i)

theorem read_pack {d e : Nat} (M : Table d e) : read (pack M) = M := by
  funext i j
  simp [read,pack,Vector.get]

def mul {d e : Nat} (R : Table d e) (S : Table e d) : Square :=
  ⟨d,fun i j => ((List.finRange e).map fun t => R i t * S t j).sum⟩

structure Move where
  d : Nat
  e : Nat
  R : Rows d e
  S : Rows e d

def verify (A B : Square) : List Move → Bool
  | [] => decide (A = B)
  | t :: ts => decide (mul (read t.R) (read t.S) = A) &&
      verify (mul (read t.S) (read t.R)) B ts

inductive Chain : Square → Square → Nat → Prop where
  | nil (A) : Chain A A 0
  | step {d e k B} (R : Table d e) (S : Table e d) :
      Chain (mul S R) B k → Chain (mul R S) B (k+1)

theorem sound {A B : Square} {l : List Move} (p : verify A B l = true) :
    Chain A B l.length := by
  induction l generalizing A with
  | nil =>
    rw [verify,decide_eq_true_iff] at p
    subst A
    exact .nil _
  | cons t l ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_iff] at p
    rw [←p.1]
    exact .step _ _ (ih p.2)

theorem complete {A B : Square} {k : Nat} (p : Chain A B k) :
    ∃ l : List Move, l.length = k ∧ verify A B l = true := by
  induction p with
  | nil => exact ⟨[],rfl,by simp [verify]⟩
  | step R S _ ih =>
    obtain ⟨l,rfl,h⟩ := ih
    exact ⟨⟨_,_,pack R,pack S⟩::l,rfl,by simp [verify,read_pack,h]⟩

#print axioms sound
#print axioms complete
end SFTCertificate

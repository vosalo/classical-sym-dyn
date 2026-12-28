import SFTDimension.RotorCalibrationOrder
import SFTDimension.RotorBoardIntertwine

/-! Explicit rank enlargement for simultaneous finitely many isolated
orbit calibrators. There are exactly N active coordinates and three
permanently inactive indices, plus any pre-existing rank. -/
namespace SFTDimension.Signed.Countdown.RotationStage.Family
open LayerSymbol LayerSymbol.Laws LayerSymbol.Poly RelativeFiniteCover RelativeRankDescent

abbrev Rank (d N : Nat) := d+(N+3)

def length (d N : Nat) (i : Fin (Rank d N)) : Nat := if i.val<N then i.val+2 else 0

def periods (d N : Nat) (i : Fin (Rank d N)) : Option Nat :=
  if i.val<N then some (i.val+2) else none

def marks (d N : Nat) (k : Nat) : Triple (Fin (Rank d N)) where
  a := ⟨if k<N then k else N+2,by dsimp [Rank]; split <;> omega⟩
  b := ⟨N,by dsimp [Rank]; omega⟩
  c := ⟨N+1,by dsimp [Rank]; omega⟩
  ab := by intro e; have h:=congrArg Fin.val e; simp only at h; split at h <;> omega
  bc := by intro e; have h:=congrArg Fin.val e; simp only at h; omega
  ac := by intro e; have h:=congrArg Fin.val e; simp only at h; split at h <;> omega

theorem length_bound (d N : Nat) (i : Fin (Rank d N)) : length d N i≤N+1 := by
  unfold length;split <;> omega

theorem length_a (d N k : Nat) (hk:k<N) : length d N (marks d N k).a=k+2 := by simp [marks,length,hk]

theorem length_b (d N k : Nat) : length d N (marks d N k).b=0 := by simp [marks,length]

theorem length_inj (d N : Nat) (i j : Fin (Rank d N)) (hi : 0<length d N i)
    (eq:length d N i=length d N j) : i=j := by
  apply Fin.ext
  have p := hi
  unfold length at p eq
  split at p <;> rename_i h
  · rw [if_pos h] at eq
    split at eq <;> omega
  · omega

theorem marked_table (d N : Nat) (i j : Fin (Rank d N)) (h : Nat) :
    rotorTable (periods d N) i j h=if i=j ∧ h+1=length d N i then 1 else 0 := by
  by_cases q:i.val<N <;> simp [rotorTable,periods,length,q,eq_comm]

theorem table_bound (d N : Nat) : TableBound (rotorTable (periods d N)) (N+1) := by
  intro i j h hb
  rw [marked_table,if_neg]
  intro t
  have := length_bound d N i
  omega

theorem marks_intertwine (d N : Nat) (v : Digits N) :
    leftApply (leftRead (marks d N) N v) (presentation (rotorTable (periods d N)))=
    rightApply (rightRead (marks d N) N v) (presentation (rotorTable (periods d N))) := by
  apply family_presentation _ _ _ _
  · intro i m e
    unfold periods at e
    split at e <;> simp at e <;> omega
  · intro k hk; simp [periods,marks,hk]
  · intro k hk; simp [periods,marks]

/-- The remaining input is precisely the physical countdown rotor walk
for the already fixed table; no further matrix or rank choices remain. -/
def calibratedBoard (d N : Nat)
    (physical : ∀ H (pos : 0<H),N+1<H→
      Nonempty (ClockRotors pos (rotorTable (periods d N)) (marks d N) N)) : Board (marks d N) N :=
  { M:=rotorTable (periods d N),D:=N+1,bound:=table_bound d N,rotors:=physical,intertwine:=marks_intertwine d N }

theorem stable_from_physical
    (physical : ∀ d N H (pos : 0<H),N+1<H→
      Nonempty (ClockRotors pos (rotorTable (periods d N)) (marks d N) N))
    {d n : Nat} (T : Triple (Fin d)) : StableFullOrder T n := by
  apply stable_order_of_boards _ T n
  intro d N
  exact ⟨N+3,marks d N,⟨calibratedBoard d N (physical d N)⟩⟩

#print axioms marks_intertwine
#print axioms stable_from_physical
end SFTDimension.Signed.Countdown.RotationStage.Family

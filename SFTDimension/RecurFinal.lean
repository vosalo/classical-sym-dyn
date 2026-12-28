import SFTDimension.RecurDecision

namespace SFTDimension.Shear.Recur
open Signed WanderReturn Components ClockTrace
variable {d e : Nat}

def remaining (A : Mat d d) (B : Mat e e) :=
  Unresolved A B ∧ OneForward A B ∧ OneForward (part A false) (part B false) ∧
  ¬ CoveredSide A ∧ ¬ CoveredSide B ∧ ¬ CoveredSide (part A false) ∧ ¬ CoveredSide (part B false)

def decideAll (A : Mat d d) (B : Mat e e) : Option Bool :=
  match mixed A B with
  | some b => some b
  | none =>
    match mixed (part A false) (part B false) with
    | some b => some (Combine.reduce fast (part A true) (part B true) && b)
    | none => frontier A B

theorem decideAll_spec (A : Mat d d) (B : Mat e e) :
    match decideAll A B with
    | none => remaining A B
    | some b => b = true ↔ Topology.Conjugate A B := by
  have x := mixed_spec A B
  have y := mixed_spec (part A false) (part B false)
  have z := frontier_spec A B
  unfold decideAll
  cases h : mixed A B <;> rw [h] at x
  case some => exact x.2.trans AllSFT.conjugate_iff.symm
  dsimp only
  cases k : mixed (part A false) (part B false) <;> rw [k] at y
  case some =>
    dsimp only
    rw [Bool.and_eq_true, nonwandering (.inl (antichain_iff.mpr isolated_nonwandering)),
      y.2,←AllSFT.conjugate_iff,split_iff (A:=A) (B:=B)]
    exact ⟨fun ⟨a,b⟩ t => by cases t; exact b; exact a, fun f => ⟨f true,f false⟩⟩
  dsimp only
  cases l : frontier A B <;> rw [l] at z
  · exact ⟨z.1,z.2.1,z.2.2,x.1,x.2,y⟩
  · exact z

def run (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :=
  decideAll (matrix P) (matrix Q)

theorem run_spec (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e) :
    match run P Q with
    | none => remaining (matrix P) (matrix Q)
    | some b => (b = true ↔ Topology.Conjugate (matrix P) (matrix Q)) ∧
        (b = true ↔ RawMatrixDecision.SSE P Q) := by
  have h := decideAll_spec (matrix P) (matrix Q)
  unfold run
  cases t : decideAll (matrix P) (matrix Q) <;> rw [t] at h
  · exact h
  · exact ⟨h,h.trans RawMatrixDecision.conjugate_iff⟩

theorem covered (P : RawMatrixDecision.Rect d d) (Q : RawMatrixDecision.Rect e e)
    (x : CoveredSide (matrix P) ∨ CoveredSide (matrix Q) ∨
         CoveredSide (part (matrix P) false) ∨ CoveredSide (part (matrix Q) false)) :
    ∃ b, run P Q = some b ∧ (b = true ↔ Topology.Conjugate (matrix P) (matrix Q)) ∧
        (b = true ↔ RawMatrixDecision.SSE P Q) := by
  have h := run_spec P Q
  cases t : run P Q <;> rw [t] at h
  · obtain ⟨_,_,_,a,b,c,f⟩ := h
    exact (x.elim a (fun y => y.elim b (fun z => z.elim c f))).elim
  · exact ⟨_,rfl,h⟩

#print axioms run_spec
#print axioms covered
#print axioms rawMarked_spec
#print axioms canonical_range
end SFTDimension.Shear.Recur

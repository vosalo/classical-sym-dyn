import SFTDimension.TotalMenu
import SFTDimension.TotalRun
import SFTDimension.RecurFinal

/-! No promises on the input. All clocks refer to a single witness. -/
namespace SFTDimension.Shear.Full
open Signed Components
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

def recurrent (A : Mat d d) (B : Mat e e) : Bool :=
  decideList (menus (Shear.joint A B) d A B)

theorem recurrent_iff (x : ∀ i, Reach A i i) (y : ∀ j, Reach B j j) :
    recurrent A B = true ↔ Strong A B := by
  have hn : 0 < Shear.joint A B := Nat.lcm_pos (modulus_pos A) (modulus_pos B)
  have a := wait_multiple x hn (Nat.dvd_lcm_left _ _)
  have b := wait_multiple y hn (Nat.dvd_lcm_right _ _)
  exact list_iff hn a b (menus_cover hn a b d (Nat.le_refl _))

def compare (A : Mat d d) (B : Mat e e) : Bool :=
  recurrent (prune A).M (prune B).M

theorem compare_iff : compare A B = true ↔ Strong A B := by
  rw [compare,recurrent_iff (prune A).recurrent (prune B).recurrent]
  have l := (prune A).chain
  have r := (prune B).chain
  exact ⟨fun h => l.trans (h.trans r.symm),fun h => l.symm.trans (h.trans r)⟩

open RawMatrixDecision
def run (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) : Bool := compare (matrix A) (matrix B)

theorem run_spec (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) :
    (run A B = true ↔ Topology.Conjugate (matrix A) (matrix B)) ∧
    (run A B = true ↔ RawMatrixDecision.SSE A B) :=
  ⟨compare_iff.trans AllSFT.conjugate_iff.symm,compare_iff.trans sse_iff.symm⟩

theorem chain_iff (A : Fin d → Fin d → Nat) (B : Fin e → Fin e → Nat) :
    run A B = true ↔ ∃ k, RawMatrixDecision.Chain A B k := (run_spec A B).2

theorem negative (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) :
    run A B = false ↔ ¬ RawMatrixDecision.SSE A B := by
  rw [←(run_spec A B).2]
  cases run A B <;> simp

def decideSSE (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) : Decidable (RawMatrixDecision.SSE A B) :=
  decidable_of_iff _ (run_spec A B).2

def decideConjugate (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) :
    Decidable (Topology.Conjugate (matrix A) (matrix B)) :=
  decidable_of_iff _ (run_spec A B).1

theorem agree_primitive (A : RawMatrixDecision.Rect d d) (B : RawMatrixDecision.Rect e e) (x : RawMatrixDecision.Prim A) (y : RawMatrixDecision.Prim B) :
    ClockTrace.matrixRun A B = some (run A B) := by
  cases h : run A B
  · exact (RawMatrixDecision.false_iff A B).mpr ⟨x,y,(negative A B).mp h⟩
  · exact (RawMatrixDecision.true_iff A B).mpr ⟨x,y,(run_spec A B).2.mp h⟩

#print axioms run_spec
#print axioms chain_iff
#print axioms negative
#print axioms decideSSE
#print axioms decideConjugate
#print axioms agree_primitive
end SFTDimension.Shear.Full

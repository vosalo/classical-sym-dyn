import SFTDimension.ClockExact
import SFTDimension.ExactRange

/-! Terminating decision at time one. Both the primitive input program
and the component reduction use only the computed data. -/
namespace SFTDimension.ClockTrace
open Signed PreparedActualExistence
open PerronSpectralClosure (spectral_input)
open CauchyRatDraft (q_arch)
variable {d e : Nat} {X : Mat d d} {Y : Mat e e}

theorem decides (px : Primitive X) (py : Primitive Y) :
    run X Y = some true ↔ Topology.Conjugate X Y :=
  (compatible_iff px py).trans (PerronSpectralClosure.conjugate_iff_compatible px py).symm

theorem bool_correct (px : Primitive X) (py : Primitive Y) :
    algorithm X Y px py = true ↔ Topology.Conjugate X Y := by
  rw [← decides px py,run_on px py,Option.some.injEq]

theorem matrix_decides (A : Fin d → Fin d → Nat) (B : Fin e → Fin e → Nat)
    (px : Primitive (matrix A)) (py : Primitive (matrix B)) :
    matrixRun A B = some true ↔ Strong (matrix A) (matrix B) := by
  rw [matrixRun,decides px py,AllSFT.conjugate_iff]

theorem matrix_spec (A : Fin d → Fin d → Nat) (B : Fin e → Fin e → Nat) :
    match matrixRun A B with
    | none => ¬ (Primitive (matrix A) ∧ Primitive (matrix B))
    | some b => Primitive (matrix A) ∧ Primitive (matrix B) ∧
        (b = true ↔ Topology.Conjugate (matrix A) (matrix B)) ∧
        (b = true ↔ Strong (matrix A) (matrix B)) := by
  unfold matrixRun
  by_cases x : Primitive (matrix A)
  · by_cases y : Primitive (matrix B)
    · rw [run_on x y]
      exact ⟨x,y,bool_correct x y,(bool_correct x y).trans AllSFT.conjugate_iff⟩
    · rw [run,dif_pos (isPrimitive_iff.mpr x),dif_neg (mt isPrimitive_iff.mp y)]
      exact fun h => y h.2
  · rw [run,dif_neg (mt isPrimitive_iff.mp x)]
    exact fun h => x h.1

def primitiveDecision (px : Primitive X) (py : Primitive Y) : Decidable (Topology.Conjugate X Y) :=
  decidable_of_iff _ (bool_correct px py)

def strongDecision (px : Primitive X) (py : Primitive Y) : Decidable (Strong X Y) :=
  decidable_of_iff _ ((bool_correct px py).trans AllSFT.conjugate_iff)

/-- A second implementation, using finite character rows directly. -/
def fast : Combine.Solver := packetSolve (rows universal)

theorem fast_correct : Combine.Correct fast :=
  packet_correct_spectral q_arch spectral_input (rows universal)

theorem irreducible (px : Components.Irreducible X) (py : Components.Irreducible Y) :
    Combine.pair fast X Y px py = true ↔ Topology.Conjugate X Y :=
  Combine.pair_iff fast_correct px py

theorem nonwandering (h : Components.Antichain X ∨ Components.Antichain Y) :
    Combine.reduce fast X Y = true ↔ Topology.Conjugate X Y :=
  Combine.reduce_iff_either fast_correct h

def general (X : Mat d d) (Y : Mat e e) := Combine.classify fast X Y

theorem general_spec (X : Mat d d) (Y : Mat e e) :
    match general X Y with
    | some b => b = true ↔ Topology.Conjugate X Y
    | none => Nonempty (Components.Matching X Y) ∧
        ¬ Components.Antichain X ∧ ¬ Components.Antichain Y :=
  Combine.classify_spec fast_correct X Y

#print axioms decides
#print axioms matrix_spec
#print axioms strongDecision
#print axioms irreducible
#print axioms nonwandering
#print axioms general_spec
end SFTDimension.ClockTrace

import SFTDimension.PerronRawFactors
import SFTDimension.PreparedUnconditionalAlgebra

/-! The complete proved positive-realization/classification reduction
with only ordinary scalar existence and the arithmetic packet source
left as proof inputs. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix
open PerronRawFactors CompatibleSupplierRadius
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem spectral_from_classical (compact : ConeAttainment K) (factor : FiniteFactorization K) : SpectralInput K := by
  intro d A prim _
  obtain ⟨ρ,t,f,rp,rt,st,eq⟩:=scalar_input prim compact factor
  exact ⟨ρ,f,rp,factor_shrink (by grind) (by grind) st,eq⟩

theorem conjugate_iff_compatible_classical (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
    (pa : Primitive A) (pb : Primitive B) :
    Topology.Conjugate A B ↔ ∃ U : Iso A B,Signed.Compatible U :=
  conjugate_iff_compatible_spectral arch (spectral_from_classical compact factor) pa pb

theorem all_periods_iff_iso_classical (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
    (pa : Primitive A) (pb : Primitive B) (full : TwoVertex.FullSupply A) :
    Topology.Conjugate A B ↔ Nonempty (Iso A B) :=
  all_periods_iff_iso_spectral arch (spectral_from_classical compact factor) pa pb full

theorem packet_correct_classical (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
    (r : CosetLag.Source) : Combine.Correct (packetSolve r) :=
  packet_correct_spectral arch (spectral_from_classical compact factor) r

theorem irreducible_correct_classical (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
    (r : CosetLag.Source) (pa : Components.Irreducible A) (pb : Components.Irreducible B) :
    Combine.pair (packetSolve r) A B pa pb = true ↔ Topology.Conjugate A B :=
  irreducible_correct_spectral arch (spectral_from_classical compact factor) r pa pb

theorem nonwandering_correct_classical (arch : Arch K) (compact : ConeAttainment K) (factor : FiniteFactorization K)
    (r : CosetLag.Source) (h : Components.Antichain A ∨ Components.Antichain B) :
    Combine.reduce (packetSolve r) A B = true ↔ Topology.Conjugate A B :=
  nonwandering_correct_spectral arch (spectral_from_classical compact factor) r h

#print axioms spectral_from_classical
#print axioms conjugate_iff_compatible_classical
#print axioms all_periods_iff_iso_classical
#print axioms packet_correct_classical
end SFTDimension.PreparedActualExistence

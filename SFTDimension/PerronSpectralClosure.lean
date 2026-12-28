import SFTDimension.PerronPowerDescent
import SFTDimension.PerronSmallPowerSimpleClosure
import SFTDimension.PreparedUnconditionalAlgebra

/-! Concrete spectral input for all primitive matrices. -/
namespace SFTDimension.PerronSpectralClosure
open Lean.Grind Semiring Std AnalyticMatrix
open CauchyRatDraft
open PerronConeMax PerronSmallPowerSimpleClosure
open StableFactorInverse PreparedActualExistence
noncomputable section
variable {d : Nat}

theorem concrete_eigenrow (A : SFTDimension.Mat d d) (prim : Primitive A) :
    ∃ (rho : K) (w : Fin d→K),0<rho ∧ (∀ i,0<w i) ∧
       ∀ x,rho*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x := by
  obtain ⟨lambda,w,lp,h,_,eq⟩:=PerronPowerDescent.cauchy_eigen prim
  obtain ⟨rp,re⟩:=reciprocal_eigen w lp eq
  exact ⟨lambda⁻¹,w,rp,h,re⟩

theorem spectral_input : SpectralInput K := by
  intro d A prim _
  obtain ⟨rho,w,rp,wp,we⟩:=concrete_eigenrow A prim
  cases d with
  | zero=>exact False.elim (by have :=prim.1;omega)
  | succ d=>
    obtain ⟨t,P,rt,c,inv,positive,eq⟩:=primitive_certificate q_arch prim rp wp we
    exact ⟨rho,PerronDivision.coeff P,rp,.certified t P rt c inv positive,eq⟩

theorem first_primitive : ConjugacyFront.FirstOnPrimitive :=
  PreparedActualExistence.first_spectral q_arch spectral_input

/-- Actual time-one existence criterion, unmarked. -/
theorem conjugate_iff_compatible {e : Nat} {A : SFTDimension.Mat d d}
    {B : SFTDimension.Mat e e} (pa : Primitive A) (pb : Primitive B) :
    Topology.Conjugate A B ↔ ∃ U : Iso A B,Signed.Compatible U :=
  PreparedActualExistence.conjugate_iff_compatible_spectral q_arch spectral_input pa pb

theorem all_periods_iff_iso {e : Nat} {A : SFTDimension.Mat d d}
    {B : SFTDimension.Mat e e} (pa : Primitive A) (pb : Primitive B)
    (full : TwoVertex.FullSupply A) :
    Topology.Conjugate A B ↔ Nonempty (Iso A B) :=
  PreparedActualExistence.all_periods_iff_iso_spectral q_arch spectral_input pa pb full

#print axioms concrete_eigenrow
#print axioms conjugate_iff_compatible
#print axioms all_periods_iff_iso
#print axioms spectral_input
#print axioms first_primitive
end
end SFTDimension.PerronSpectralClosure

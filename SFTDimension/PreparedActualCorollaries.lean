import SFTDimension.PreparedActualExistence

/-! Corollaries starting with arbitrary primitive nonsingleton inputs.
The ordinary dimension isomorphism supplies the common live preparation.
The field floor interface follows from the Archimedean hypothesis. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}

/-- The phase-choice family is nonempty even if no nontrivial phase
correction is ultimately required. -/
def Skeleton.zeroPhase {P : PreparedPair A B} (T : Skeleton P K) : T.PhaseChoice :=
  ⟨fun _=>0,⟨id,id,fun _=>rfl,fun _=>rfl⟩,fun _ _=>rfl,fun _=>Nat.zero_le _,fun _ _=>rfl,fun _=>rfl⟩

variable {ρ t : K} {f : Nat→K}

theorem prepare_primitive (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (arch : Arch K)
    (eig : ∃ w : Fin d→K,(∀i,0<w i) ∧ (∀x,ρ*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x))
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    ∃ (P : PreparedPair A B) (T : Skeleton P K),∀ v : T.PhaseChoice,∃ J : T.Candidate v,
      J.Accepted U→Topology.Conjugate A B := by
  obtain ⟨P⟩ := general_prepared_of_iso pa pb na nb U
  obtain ⟨T,all⟩:=prepare P U pb (ArchFloor.floor arch) arch eig ρp ρt factor detA
  exact ⟨P,T,all⟩

/-- Also expose one specific candidate without assuming that any phase
choice is accepted. This is not a conjugacy decision procedure. -/
theorem prepare_one (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (arch : Arch K)
    (eig : ∃ w : Fin d→K,(∀i,0<w i) ∧ (∀x,ρ*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x))
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    ∃ (P : PreparedPair A B) (T : Skeleton P K) (J : T.Candidate T.zeroPhase),
      J.Accepted U→Topology.Conjugate A B := by
  obtain ⟨P,T,h⟩:=prepare_primitive U pa pb na nb arch eig ρp ρt factor detA
  obtain ⟨J,g⟩:=h T.zeroPhase
  exact ⟨P,T,J,g⟩

#print axioms prepare_primitive
#print axioms prepare_one
end
end SFTDimension.PreparedActualExistence

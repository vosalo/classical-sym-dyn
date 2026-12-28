import SFTDimension.PrimitiveRootEigen

/-! The actual prepared-pair existence theorem does not require an
independent positive eigenrow input: normalized stable root data suffice. -/

namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
variable {ρ t : K} {f : Nat→K}

theorem prepare_primitive_from_factor (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (arch : Arch K)
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    ∃ (P : PreparedPair A B) (T : Skeleton P K),∀ v : T.PhaseChoice,∃ J : T.Candidate v,
      J.Accepted U→Topology.Conjugate A B :=
  prepare_primitive U pa pb na nb arch
    (PrimitiveRootEigen.eigen_exists A arch pa ρp (by grind) factor detA) ρp ρt factor detA

theorem prepare_one_from_factor (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (arch : Arch K)
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    ∃ (P : PreparedPair A B) (T : Skeleton P K) (J : T.Candidate T.zeroPhase),
      J.Accepted U→Topology.Conjugate A B :=
  prepare_one U pa pb na nb arch
    (PrimitiveRootEigen.eigen_exists A arch pa ρp (by grind) factor detA) ρp ρt factor detA

#print axioms prepare_primitive_from_factor
#print axioms prepare_one_from_factor
end
end SFTDimension.PreparedActualExistence

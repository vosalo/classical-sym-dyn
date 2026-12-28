import SFTDimension.PreparedUnconditionalAlgebra

/-! Every dependency is in the archived checked
library. This isolates an already available acceptance existence
theorem, distinct from realization of the same accepted comparison.
No new physical or algebraic assumption is used. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix AbsoluteFinalBridge
open Rectangle CommonHubMatching PhaseSupply
open StreamBalancedEndpoint AbsoluteFixedBridge AbsoluteShorteningMonotone StabilizedPaidShape
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : SFTDimension.Mat m m} {B : SFTDimension.Mat n n}

/-- For EACH compatible marked map, not merely one map in its coset,
the checked algebraic/phase proof yields a genuinely accepted prepared
comparison. This theorem leaves the subsequent physical compiler separate. -/
theorem accepted_exists (R : RichPair A B) (T : Skeleton R.P K)
    (U : SFTDimension.Iso A B) (feas : Signed.Compatible U)
    (supply : ∀ v : T.PhaseChoice, Nonempty (T.Candidate v)) :
    ∃ (v : T.PhaseChoice) (J : T.Candidate v), J.Accepted U := by
  obtain ⟨v,hv⟩ := stable_phase R T U feas supply
  obtain ⟨J⟩ := supply v
  obtain ⟨c⟩ := J.highComparison U
  have abs : NormalizedAtRank (quad T.Q.Y.rank) :=
    normalized_atRank_five (Nat.le_trans (by decide : 5 ≤ 20) (quad_twenty R T))
  exact ⟨v,J,J.accepts_high_normalized U abs c (hv J c)⟩

/-- Acceptance remains unconditional once the checked preparation
is available; an exact symbolic starting map is not needed. -/
theorem accepted_at_root_nonsingleton (U : SFTDimension.Iso A B)
    (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (arch : Arch K) {ρ : K} {f : Nat→K}
    (rp : 0<ρ) (factor : StableFactorInverse.StableFactorization ρ f)
    (eq : SeriesDeterminant.det (MarkedBorder.logicalPresentation (K:=K)
      (ShortCycleTable.unit A))=StableFactorInverse.normalized ρ f)
    (feas : Signed.Compatible U) :
    ∃ (R : RichPair A B) (T : Skeleton R.P K)
      (v : T.PhaseChoice) (J : T.Candidate v), J.Accepted U := by
  obtain ⟨t,rt,ft⟩ := StableFactorBeyond.beyond rp factor
  have eig := PrimitiveRootEigen.eigen_exists A arch pa rp (by grind) ft eq
  obtain ⟨R⟩ := general_prepared_rich pa pb na nb U
  obtain ⟨T,all⟩ := prepare R.P U pb (ArchFloor.floor arch) arch eig rp rt ft eq
  have supply (v : T.PhaseChoice) : Nonempty (T.Candidate v) := by
    obtain ⟨J,_⟩ := all v
    exact ⟨J⟩
  obtain ⟨v,J,hJ⟩ := accepted_exists R T U feas supply
  exact ⟨R,T,v,J,hJ⟩

#print axioms accepted_exists
#print axioms accepted_at_root_nonsingleton
end SFTDimension.PreparedActualExistence

import SFTDimension.PreparedPeriodicMatch
import SFTDimension.PhaseRelativeExistence
namespace SFTDimension.PreparedActualExistence
open Rectangle Retiming CoreSchedule MergeRouteAction CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Periodic PeriodicAction OrbitCount Signed.Countdown.IsoRelative
open PhaseSupply IsolatedInventory
open MarkedBorder StableFactorInverse Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open StabilizedPaidShape LayerSymbol.Poly RelativeRankDescent
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : SFTDimension.Mat m m} {B : SFTDimension.Mat n n}
variable {P : PreparedPair A B} {T : Skeleton P K} {v : T.PhaseChoice}
namespace Skeleton.Candidate
variable (J : T.Candidate v) (U : SFTDimension.Iso A B)
theorem literalLaw : LiteralLaw T.rawLeft T.rawRight (Signed.same_counts U) J (J.canonicalMatch U) (2*T.b₂) := by
  intro j hj x
  exact J.canonicalMatch_literal U hj x

theorem short_eq (j : Edge T.Q.Y.rank) (hj : j.extra<2*T.b₂) : J.L.P.old j=J.R.P.old j := by
  cases j with
  | mk s t k => exact J.matching_short t s k hj

theorem high_stable_iff_canonical (c : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H) :
    Stable (2*T.b₂-1) (readUnit (packedAuto c.defect) T.r) ↔
      ∀ p, 0<p→p≤2*T.b₂→ sg (J.canonicalMatch U) p=Signed.chi U p := by
  rw [J.high_stable_match_iff U c J.matchHeight_pos J.matchHeight_left J.matchHeight_right]
  constructor
  · intro h p hp hle
    exact (J.canonicalMatch_cost U hp).mpr (h p hp hle)
  · intro h p hp hle
    exact (J.canonicalMatch_cost U hp).mp (h p hp hle)
end Skeleton.Candidate
variable (R : RichPair A B) (T : Skeleton R.P K) (U : SFTDimension.Iso A B)
/-- The selected phase works for every subsequently supplied candidate and high exact comparison. No starting intershift conjugacy is assumed. -/
theorem stable_phase (feas : Signed.Compatible U)
    (all : ∀ v : T.PhaseChoice, Nonempty (T.Candidate v)) :
    ∃ v : T.PhaseChoice,∀ J : T.Candidate v,
      ∀ c : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H,
      Stable (2*T.b₂-1) (readUnit (packedAuto c.defect) T.r) := by
  obtain ⟨target,ht,cost⟩ := target_of_compatible U feas
  obtain ⟨J₀⟩ := all T.zeroPhase
  let base := J₀.canonicalMatch U
  let hb := J₀.canonicalMatch_commutes U
  let v := relativePhase T base target hb ht
  refine ⟨v,fun J c=>?_⟩
  apply (J.high_stable_iff_canonical U c).mpr
  intro p hp hle
  have lh : 2*T.b₂≤T.h := by have a:=T.deepOrdinary;have b:=T.ordinary;omega
  have S := skeleton_supply R T T.hn
  have e := phase_relative_cost base target hb ht T.rawLeft T.rawRight (Signed.same_counts U)
    S lh J₀ J (J.canonicalMatch U) (J.canonicalMatch_commutes U)
    J₀.short_eq J.short_eq (J₀.literalLaw U) (J.literalLaw U) hp hle
  exact e.trans (cost p hp)

theorem conditional_close (feas : Signed.Compatible U)
    (all : ∀ v : T.PhaseChoice,∃ J : T.Candidate v,J.Accepted U→Topology.Conjugate A B)
    (abs : AbsolutePolynomialBridge.AbsoluteAtRank (quad T.Q.Y.rank)) : Topology.Conjugate A B := by
  have supply (v : T.PhaseChoice) : Nonempty (T.Candidate v) := by
    obtain ⟨J,_⟩:=all v
    exact ⟨J⟩
  obtain ⟨v,hv⟩:=stable_phase R T U feas supply
  obtain ⟨J,close⟩:=all v
  obtain ⟨c⟩:=J.highComparison U
  exact close ((J.accepts_high_iff U abs c).mpr (hv J c))
variable {ρ t : K} {f : Nat→K}
/-- First conjugacy follows directly from a feasible dimension comparison, conditional on scalar spectral input and fixed-rank elementarity. -/
theorem conditional_first (U : SFTDimension.Iso A B) (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=true) (nb : MissingPeriod.hasCutoff B=true)
    (arch : Arch K)
    (eig : ∃ w : Fin m→K,(∀i,0<w i) ∧ (∀x,ρ*PerronTraceEval.rowDot w (A x)=PerronTraceEval.rowDot w x))
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (abs : ∀ d,3≤d→AbsolutePolynomialBridge.AbsoluteAtRank d)
    (feas : Signed.Compatible U) : Topology.Conjugate A B := by
  obtain ⟨R⟩ := general_prepared_rich pa pb na nb U
  obtain ⟨T,all⟩:=prepare R.P U pb (ArchFloor.floor arch) arch eig ρp ρt factor detA
  exact conditional_close R T U feas all (abs _ (quad_large T))
#print axioms stable_phase
#print axioms conditional_close
#print axioms conditional_first
end
end SFTDimension.PreparedActualExistence

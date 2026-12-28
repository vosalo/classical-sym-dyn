import SFTDimension.PreparedFinalReduction
import SFTDimension.AbsoluteFixedBridge

/-! Only normalized fixed-rank defects require ordinary elementarity.
The reduction to one fixed-arity arithmetic assertion and the coset
packet interface keeps every remaining input explicit. -/
namespace SFTDimension.PreparedActualExistence
open Rectangle Retiming CoreSchedule MergeRouteAction CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Periodic PeriodicAction OrbitCount Signed.Countdown.IsoRelative
open PhaseSupply IsolatedInventory
open MarkedBorder StableFactorInverse Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open StabilizedPaidShape LayerSymbol.Poly RelativeRankDescent
open AbsoluteFixedBridge AbsoluteShorteningMonotone
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : SFTDimension.Mat m m} {B : SFTDimension.Mat n n}
variable {P : PreparedPair A B} {T : Skeleton P K} {v : T.PhaseChoice}
namespace Skeleton.Candidate
variable (J : T.Candidate v) (U : SFTDimension.Iso A B)
theorem accepts_high_normalized (abs : NormalizedAtRank (quad T.Q.Y.rank))
    (c : Comparison (twicePres J.DL) (twicePres J.DR) (dimHom (J.I U).act (J.I U).forward) T.H)
    (zero : Stable (2*T.b₂-1) (readUnit (packedAuto c.defect) T.r)) : J.Accepted U := by
  obtain ⟨b,_,_,eq⟩:=J.high_lowers U c
  apply (J.accepted_iff U).mpr
  refine ⟨⟨b,by rw [eq]; exact zero⟩,?_⟩
  intro x
  have p := b₂_positive (T:=T)
  exact balanced_fixed_word x (by omega) abs
end Skeleton.Candidate

variable (R : RichPair A B) (T : Skeleton R.P K) (U : SFTDimension.Iso A B)
theorem close_normalized (feas : Signed.Compatible U)
    (all : ∀ v : T.PhaseChoice,∃ J : T.Candidate v,J.Accepted U→Topology.Conjugate A B)
    (abs : NormalizedAtRank (quad T.Q.Y.rank)) : Topology.Conjugate A B := by
  have supply (v : T.PhaseChoice) : Nonempty (T.Candidate v) := by
    obtain ⟨J,_⟩:=all v
    exact ⟨J⟩
  obtain ⟨v,hv⟩:=stable_phase R T U feas supply
  obtain ⟨J,close⟩:=all v
  obtain ⟨c⟩:=J.highComparison U
  exact close (J.accepts_high_normalized U abs c (hv J c))

theorem quad_twenty : 20≤quad T.Q.Y.rank := by
  have a:=T.coreLarge
  have b:=T.Q.Y.core
  rw [quad_eq]; omega

/-- The arithmetic arity 4 is independent of the two graph ranks. The
proof needs only normalized defects at ranks at least twenty. -/
theorem all_first_shortening (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) : ConjugacyFront.FirstOnPrimitive := by
  intro i j X Y px py
  rintro ⟨U,feas⟩
  rcases primitive_split U px py with yes | ⟨na,nb⟩
  · exact yes
  obtain ⟨ρ,f,rp,factor,eq⟩:=spectral X px na
  obtain ⟨t,rt,ft⟩ := StableFactorBeyond.beyond rp factor
  have eig := PrimitiveRootEigen.eigen_exists X arch px rp (by grind) ft eq
  obtain ⟨R⟩ := general_prepared_rich px py na nb U
  obtain ⟨T,all⟩:=prepare R.P U py (ArchFloor.floor arch) arch eig rp rt ft eq
  exact close_normalized R T U feas all
    (normalized_atRank shorten (Nat.le_trans (by decide : 5≤20) (quad_twenty R T)))

theorem conjugate_iff_compatible_shortening (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (pa : Primitive A) (pb : Primitive B) :
    Topology.Conjugate A B ↔ ∃ U : SFTDimension.Iso A B,Signed.Compatible U := by
  constructor
  · intro h
    obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp h)
    exact ⟨U,Signed.path_compatible (U:=U) p⟩
  · exact all_first_shortening arch spectral shorten A B pa pb

theorem all_periods_iff_iso_shortening (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (pa : Primitive A) (pb : Primitive B) (full : TwoVertex.FullSupply A) :
    Topology.Conjugate A B ↔ Nonempty (SFTDimension.Iso A B) := by
  rw [conjugate_iff_compatible_shortening arch spectral shorten pa pb]
  exact ⟨fun ⟨U,_⟩=>⟨U⟩,fun ⟨U⟩=>⟨U,TwoVertex.feasible full (OrbitCount.covers A) _⟩⟩

theorem mixing_exact_shortening (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (l : LagModulus.Limit) : Combine.Correct l.solve :=
  l.correct (all_first_shortening arch spectral shorten)

theorem mixing_coset_exact (arch : Arch K) (spectral : SpectralInput K)
    (shorten : Shortening 4) (r : CosetLag.Source) : Combine.Correct r.limit.solve :=
  mixing_exact_shortening arch spectral shorten r.limit

#print axioms Skeleton.Candidate.accepts_high_normalized
#print axioms close_normalized
#print axioms all_first_shortening
#print axioms conjugate_iff_compatible_shortening
#print axioms all_periods_iff_iso_shortening
#print axioms mixing_coset_exact
end
end SFTDimension.PreparedActualExistence

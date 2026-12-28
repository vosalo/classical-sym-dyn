import SFTDimension.PreparedDecisionFront
import SFTDimension.FullLagLimit

/-! For eventual rank one, the normalized determinant has only a
Perron linear factor. The coefficient field is the already available
rational field, and the arithmetic front end is the existing gcd-based
full-shift test. No global spectral or coset-source input is needed. -/
namespace SFTDimension.PreparedActualExistence
open Rectangle Retiming CoreSchedule MergeRouteAction CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant SeriesInverse
open Periodic PeriodicAction OrbitCount Signed.Countdown.IsoRelative
open PhaseSupply IsolatedInventory
open MarkedBorder StableFactorInverse Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open FreePolynomialMatrix WeightedTableDet ExactBalancedCompiler StableWeightedNormal StreamBalancedEndpoint
open StabilizedPaidShape LayerSymbol.Poly RelativeRankDescent
open AbsoluteFixedBridge AbsoluteShorteningMonotone
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}

theorem first_from_root_shortening (U : SFTDimension.Iso A B) (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K) {ρ : K} {f : Nat→K} (rp : 0<ρ) (factor : StableFactorization ρ f)
    (eq : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (shorten : Shortening 4) (feas : Signed.Compatible U) : Topology.Conjugate A B := by
  rcases primitive_split U pa pb with yes | ⟨na,nb⟩
  · exact yes
  obtain ⟨t,rt,ft⟩ := StableFactorBeyond.beyond rp factor
  have eig := PrimitiveRootEigen.eigen_exists A arch pa rp (by grind) ft eq
  obtain ⟨R⟩ := general_prepared_rich pa pb na nb U
  obtain ⟨T,all⟩:=prepare R.P U pb (ArchFloor.floor arch) arch eig rp rt ft eq
  exact close_normalized R T U feas all
    (normalized_atRank shorten (Nat.le_trans (by decide : 5≤20) (quad_twenty R T)))

open Little

theorem determinant_one_by_one (F : M K 1) : det F=F 0 0 := by
  unfold det lap IntegralRounding.sum
  funext n
  simp only [SeriesDeterminant.signed,Fin.val_castSucc,Fin.val_last,if_true]
  change (0:K)+mul (F 0 0) (unit K) n=F 0 0 n
  rw [mul_unit,AddCommMonoid.zero_add]

theorem full_det (n : Nat) (hn : 0<n) :
    det (logicalPresentation (K:=Rat) (ShortCycleTable.unit (full n))) = normalized (1/(n:Rat)) (unit Rat) := by
  have np : (0:Rat)<(n:Rat) := Rat.natCast_pos.mpr hn
  have rp : (0:Rat)<1/(n:Rat) := by rw [Field.div_eq_mul_inv,one_mul]; exact Rat.inv_pos.mpr np
  rw [determinant_one_by_one,normalized_eq (show (1:Rat)/(n:Rat)≠0 by grind),mul_unit]
  change PrimitiveRootEigen.ordinary (K:=Rat) (full n) 0 0 = _
  funext k
  rw [PrimitiveRootEigen.ordinary_entry]
  unfold PrimitiveRootEigen.aval full unitVec StableFactorInverse.poly2
  simp only [Fin.isValue,if_true]
  have inv : ((1:Rat)/(n:Rat))⁻¹=n := by
    rw [Field.div_eq_mul_inv,one_mul,Field.inv_inv]
  rw [inv]
  simp [Rat.intCast_natCast,AddCommMonoid.add_zero]

theorem full_pair_first (shorten : Shortening 4) (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) (U : SFTDimension.Iso A B) : Topology.Conjugate A B := by
  obtain ⟨n,ha,_⟩ := FullLagLimit.common D U
  obtain ⟨hn,k,R,S,p⟩ := LagBound.findFull_iff.mp ha
  have f := WeightedTableDet.unit_invariant (K:=Rat) (SE.iso (k:=k) (l:=0) p)
  exact first_from_root_shortening U pa pb rationalArch (by rw [Field.div_eq_mul_inv,one_mul]; exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn) : (0:Rat)<1/(n:Rat))
    StableFactorization.one (f.trans (full_det n hn)) shorten (FullLagLimit.automatic pa pb D U)

/-- Decision on the entire eventual-rank-one domain; no call to the
external coset packet source and no scalar factorization assumption. -/
theorem full_pair_exact (shorten : Shortening 4) (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : FullLagLimit.check A B=true ↔ Topology.Conjugate A B := by
  rw [FullLagLimit.iso_iff D]
  refine ⟨fun ⟨U⟩=>full_pair_first shorten pa pb D U,?_⟩
  intro h
  obtain ⟨U,_⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp h)
  exact ⟨U⟩

theorem full_pair_sse (shorten : Shortening 4) (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : FullLagLimit.check A B=true ↔ Strong A B :=
  (full_pair_exact shorten pa pb D).trans AllSFT.conjugate_iff

#print axioms first_from_root_shortening
#print axioms full_det
#print axioms full_pair_first
#print axioms full_pair_exact
#print axioms full_pair_sse
end SFTDimension.PreparedActualExistence

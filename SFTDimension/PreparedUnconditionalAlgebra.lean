import SFTDimension.PreparedFullShiftReduction
import SFTDimension.AbsoluteFinalBridge
import SFTDimension.PerronEigenFactors

/-! Discharge the final ordinary polynomial-algebra premise. The
full-shift domain requires neither a scalar existence premise nor a
supplied arithmetic coset source. General primitive pairs require the
scalar existence and packet-source construction, explicitly. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix AbsoluteFinalBridge
open SeriesDeterminant MarkedBorder StableFactorInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem first_spectral (arch : Arch K) (spectral : SpectralInput K) : ConjugacyFront.FirstOnPrimitive :=
  all_first_shortening arch spectral shortening_four

theorem first_root (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K) {ρ : K} {f : Nat→K} (rp : 0<ρ) (factor : StableFactorization ρ f)
    (eq : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (feas : Signed.Compatible U) : Topology.Conjugate A B :=
  first_from_root_shortening U pa pb arch rp factor eq shortening_four feas

theorem conjugate_iff_compatible_spectral (arch : Arch K) (spectral : SpectralInput K)
    (pa : Primitive A) (pb : Primitive B) :
    Topology.Conjugate A B ↔ ∃ U : Iso A B,Signed.Compatible U :=
  conjugate_iff_compatible_shortening arch spectral shortening_four pa pb

theorem all_periods_iff_iso_spectral (arch : Arch K) (spectral : SpectralInput K)
    (pa : Primitive A) (pb : Primitive B) (full : TwoVertex.FullSupply A) :
    Topology.Conjugate A B ↔ Nonempty (Iso A B) :=
  all_periods_iff_iso_shortening arch spectral shortening_four pa pb full

theorem packet_correct_spectral (arch : Arch K) (spectral : SpectralInput K)
    (r : CosetLag.Source) : Combine.Correct (packetSolve r) :=
  packetSolve_correct arch spectral shortening_four r

theorem irreducible_correct_spectral (arch : Arch K) (spectral : SpectralInput K)
    (r : CosetLag.Source) (pa : Components.Irreducible A) (pb : Components.Irreducible B) :
    Combine.pair (packetSolve r) A B pa pb = true ↔ Topology.Conjugate A B :=
  irreducible_packet_iff arch spectral shortening_four r pa pb

theorem nonwandering_correct_spectral (arch : Arch K) (spectral : SpectralInput K)
    (r : CosetLag.Source) (h : Components.Antichain A ∨ Components.Antichain B) :
    Combine.reduce (packetSolve r) A B = true ↔ Topology.Conjugate A B :=
  nonwandering_packet_iff arch spectral shortening_four r h

/-- The full-shift comparison class is now decidable with no arithmetic,
scalar existence or positive-realization assumptions. -/
theorem full_domain_correct (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : FullLagLimit.check A B=true ↔ Topology.Conjugate A B :=
  full_pair_exact shortening_four pa pb D

theorem full_domain_sse (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : FullLagLimit.check A B=true ↔ Strong A B :=
  full_pair_sse shortening_four pa pb D

theorem full_domain_iso (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : Topology.Conjugate A B ↔ Nonempty (Iso A B) :=
  (full_domain_correct pa pb D).symm.trans (FullLagLimit.iso_iff D)

def full_domain_rules (A : Mat d d) (B : Mat e e) (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : Option (MinimalRules.Answer A B) :=
  MinimalRules.fromDecision A B _ (full_domain_correct pa pb D)

theorem full_domain_rules_iff (pa : Primitive A) (pb : Primitive B)
    (D : FullLagLimit.domain A B=true) : (full_domain_rules A B pa pb D).isSome=true ↔ Topology.Conjugate A B :=
  MinimalRules.fromDecision_iff _ _

/-- A primitive presentation shift equivalent to the full n-shift is
already strongly shift equivalent to it. This is the ordinary (not
stable or powered) assertion. -/
theorem full_shift_sse {n l : Nat} {R : Mat d 1} {S : Mat 1 d}
    (pa : Primitive A) (hn : 0<n) (p : SE A (Little.full n) R S l) :
    Strong A (Little.full n) := by
  have h := LagBound.findFull_iff.mpr ⟨hn,l,R,S,p⟩
  have D : FullLagLimit.domain A (Little.full n)=true := by simp [FullLagLimit.domain,h]
  exact AllSFT.conjugate_iff.mp ((full_domain_iso pa (Little.full_primitive hn) D).mpr
    ⟨SE.iso (k:=l) (l:=0) p⟩)

theorem full_shift_conjugacy {n l : Nat} {R : Mat d 1} {S : Mat 1 d}
    (pa : Primitive A) (hn : 0<n) (p : SE A (Little.full n) R S l) :
    Topology.Conjugate A (Little.full n) :=
  AllSFT.conjugate_iff.mpr (full_shift_sse pa hn p)

#print axioms first_spectral
#print axioms first_root
#print axioms conjugate_iff_compatible_spectral
#print axioms all_periods_iff_iso_spectral
#print axioms packet_correct_spectral
#print axioms full_domain_correct
#print axioms full_domain_sse
#print axioms full_domain_iso
#print axioms full_domain_rules_iff
#print axioms full_shift_sse
#print axioms full_shift_conjugacy
end SFTDimension.PreparedActualExistence


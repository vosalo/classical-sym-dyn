import SFTDimension.PreparedPhaseAcceptance
import SFTDimension.PreparedAllPrimitive
import SFTDimension.CosetLag

/-! End-to-end reduction of mixing conjugacy to the scalar spectral,
fixed-rank polynomial, and arithmetic inputs. The former first-path
assumption is no longer an independent dynamical premise. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
open Periodic OrbitCount
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}

/-- The precise external scalar existence statement: an actual normalized
factorization with strict separation of every non-Perron factor. The
positive trace and the outer radius are then consequences, not premises. -/
def SpectralInput (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] : Prop :=
  ∀ {d : Nat} (A : SFTDimension.Mat d d),Primitive A→MissingPeriod.hasCutoff A=true→
    ∃ (ρ : K) (f : Nat→K),0<ρ ∧ StableFactorization ρ f ∧
      det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f

def AbsoluteInput : Prop := ∀ d,3≤d→AbsolutePolynomialBridge.AbsoluteAtRank d

/-- The same theorem for every primitive pair, including the singleton.
The proof invokes no earlier positive map between A and B. -/
theorem first_from_root (U : SFTDimension.Iso A B) (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K) {ρ : K} {f : Nat→K} (ρp : 0<ρ) (factor : StableFactorization ρ f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (abs : AbsoluteInput) (feas : Signed.Compatible U) : Topology.Conjugate A B := by
  rcases primitive_split U pa pb with yes | ⟨na,nb⟩
  · exact yes
  obtain ⟨t,rt,ft⟩ := StableFactorBeyond.beyond ρp factor
  exact conditional_first U pa pb na nb arch
    (PrimitiveRootEigen.eigen_exists A arch pa ρp (by grind) ft detA) ρp rt ft detA abs feas

theorem all_first (arch : Arch K) (spectral : SpectralInput K) (abs : AbsoluteInput) :
    ConjugacyFront.FirstOnPrimitive := by
  intro i j X Y px py
  rintro ⟨U,feas⟩
  rcases primitive_split U px py with yes | ⟨na,nb⟩
  · exact yes
  obtain ⟨ρ,f,rp,factor,eq⟩:=spectral X px na
  exact first_from_root U px py arch rp factor eq abs feas

theorem conjugate_iff_compatible (arch : Arch K) (spectral : SpectralInput K) (abs : AbsoluteInput)
    (pa : Primitive A) (pb : Primitive B) :
    Topology.Conjugate A B ↔ ∃ U : SFTDimension.Iso A B,Signed.Compatible U := by
  constructor
  · intro h
    obtain ⟨U,p⟩ := strong_iff_path.mp (AllSFT.conjugate_iff.mp h)
    exact ⟨U,Signed.path_compatible (U:=U) p⟩
  · exact all_first arch spectral abs A B pa pb

/-- Exact decision from a supplied certified lag modulus. No additional
first-conjugacy or SG-sufficiency premise is used. -/
theorem mixing_exact (arch : Arch K) (spectral : SpectralInput K) (abs : AbsoluteInput)
    (l : LagModulus.Limit) : Combine.Correct l.solve :=
  l.correct (all_first arch spectral abs)

theorem mixing_arithmetic_exact (arch : Arch K) (spectral : SpectralInput K) (abs : AbsoluteInput)
    (r : ConjugacyFront.Arithmetic) : Combine.Correct (ConjugacyFront.mixing r) :=
  (ConjugacyFront.mixing_iff r).mpr (all_first arch spectral abs)

/-- When all least periods ≥2 are present, no SG feasibility restriction
remains for unmarked conjugacy. The same scalar and fixed-rank algebraic
inputs suffice, independently of any arithmetic generation assumption. -/
theorem all_periods_iff_iso (arch : Arch K) (spectral : SpectralInput K) (abs : AbsoluteInput)
    (pa : Primitive A) (pb : Primitive B) (full : TwoVertex.FullSupply A) :
    Topology.Conjugate A B ↔ Nonempty (SFTDimension.Iso A B) := by
  rw [conjugate_iff_compatible arch spectral abs pa pb]
  exact ⟨fun ⟨U,_⟩=>⟨U⟩,fun ⟨U⟩=>⟨U,TwoVertex.feasible full (OrbitCount.covers A) _⟩⟩

#print axioms first_from_root
#print axioms all_first
#print axioms conjugate_iff_compatible
#print axioms mixing_exact
#print axioms mixing_arithmetic_exact
#print axioms all_periods_iff_iso
end
end SFTDimension.PreparedActualExistence

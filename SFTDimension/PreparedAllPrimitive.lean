import SFTDimension.PreparedRootCorollaries
import SFTDimension.StableFactorBeyond

/-! The finite-period-cutoff test is an exact invariant for ordered-dimensional
primitive matrices. Its exceptional false case is the singleton shift,
which has a direct time-one conjugacy, so no additional input exclusion is
needed in stating the preparation reduction. -/

namespace SFTDimension.PreparedActualExistence
open Bipartite PeriodBound OrbitCount
variable {d e : Nat} {A : Mat d d} {B : Mat e e}

theorem cutoff_equal (U : Iso A B) (pa : Primitive A) (pb : Primitive B) :
    MissingPeriod.hasCutoff A=MissingPeriod.hasCutoff B := by
  have fwd {m n : Nat} {M : Mat m m} {N : Mat n n}
      (pm : Primitive M) (h : count M=count N)
      (yes : MissingPeriod.hasCutoff M=true) : MissingPeriod.hasCutoff N=true := by
    cases t : MissingPeriod.hasCutoff N
    · have hp := MissingPeriod.uniform_cutoff pm yes (m*(m-1)+2) (by omega)
      rw [h] at hp
      exact False.elim (MissingPeriod.singleton_missing t (by omega) (positive_iff.mp hp))
    · rfl
  cases a : MissingPeriod.hasCutoff A
  · cases b : MissingPeriod.hasCutoff B
    · rfl
    · have c := fwd pb (Signed.same_counts U).symm b
      rw [a] at c
      contradiction
  · exact (fwd pa (Signed.same_counts U) a).symm

theorem singleton_arrow (no : MissingPeriod.hasCutoff A=false) (a b : Arrow A) :
    a=b := by
  have dim : d≤1 := by
    by_cases large : 1<d
    · simp [MissingPeriod.hasCutoff,large] at no
    · omega
  have small (i : Fin d) : mult A i i≤1 := by
    apply Nat.le_of_not_gt
    intro big
    have yes : MissingPeriod.hasCutoff A = true := by
      rw [MissingPeriod.hasCutoff,Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨i,List.mem_finRange i,decide_eq_true big⟩)
    rw [yes] at no
    contradiction
  obtain ⟨i,k,r⟩ := a
  obtain ⟨s,t,q⟩ := b
  have e₁ : k=i := by omega
  have e₂ : s=i := by omega
  have e₃ : t=i := by omega
  subst k s t
  have := small i
  rw [show r=q by omega]

theorem singleton_conjugate (pa : Primitive A) (pb : Primitive B)
    (na : MissingPeriod.hasCutoff A=false) (nb : MissingPeriod.hasCutoff B=false) :
    Topology.Conjugate A B := by
  obtain ⟨g,C,hc⟩ := chooseCycle pa ⟨0,pa.1⟩
  obtain ⟨j,D,hd⟩ := chooseCycle pb ⟨0,pb.1⟩
  let x := C.repeatPoint hc.pos
  let y := D.repeatPoint hd.pos
  apply Topology.block_iff.mp
  refine ⟨⟨fun _=>y,fun _=>x,?_,?_,0,0,?_,?_⟩⟩
  · intro z; exact Point.ext (funext fun _=>singleton_arrow na _ _)
  · intro z; exact Point.ext (funext fun _=>singleton_arrow nb _ _)
  · intro _ _ _ _ _;exact singleton_arrow nb _ _
  · intro _ _ _ _ _;exact singleton_arrow na _ _

theorem primitive_split (U : Iso A B) (pa : Primitive A) (pb : Primitive B) :
    Topology.Conjugate A B ∨ (MissingPeriod.hasCutoff A=true ∧ MissingPeriod.hasCutoff B=true) := by
  cases a : MissingPeriod.hasCutoff A
  · exact .inl (singleton_conjugate pa pb a ((cutoff_equal U pa pb).symm.trans a))
  · exact .inr ⟨rfl,(cutoff_equal U pa pb).symm.trans a⟩

open Lean.Grind Semiring Std AnalyticMatrix SeriesDeterminant
open Rectangle MarkedBorder StableFactorInverse CommonHubMatching
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {ρ t : K} {f : Nat→K}

/-- Every primitive pair with an ordered dimension isomorphism: the
singleton case is already conjugate; otherwise the actual preparation
is available uniformly in the admitted phase choice. -/
theorem prepare_all_from_factor (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K)
    (ρp : 0<ρ) (ρt : ρ<t) (factor : StableFactorization t f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    Topology.Conjugate A B ∨
    (∃ (P : PreparedPair A B) (T : Skeleton P K),∀ v : T.PhaseChoice,∃ J : T.Candidate v,
      J.Accepted U→Topology.Conjugate A B) := by
  rcases primitive_split U pa pb with yes | ⟨na,nb⟩
  · exact .inl yes
  · exact .inr (prepare_primitive_from_factor U pa pb na nb arch ρp ρt factor detA)

/-- Strict spectral separation at rho, without a prescribed analytic
outer radius or independent eigenrow, suffices for the actual
preparation reduction. -/
theorem prepare_all_at_root (U : Iso A B) (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K)
    (ρp : 0<ρ) (factor : StableFactorization ρ f)
    (detA : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    Topology.Conjugate A B ∨
    (∃ (P : PreparedPair A B) (T : Skeleton P K),∀ v : T.PhaseChoice,∃ J : T.Candidate v,
      J.Accepted U→Topology.Conjugate A B) := by
  obtain ⟨t,rt,ft⟩:=StableFactorBeyond.beyond ρp factor
  exact prepare_all_from_factor U pa pb arch ρp rt ft detA

#print axioms prepare_all_at_root
#print axioms cutoff_equal
#print axioms singleton_conjugate
#print axioms primitive_split
#print axioms prepare_all_from_factor
end
end SFTDimension.PreparedActualExistence

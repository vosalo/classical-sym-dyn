import SFTDimension.MarkedActualPrepare
import SFTDimension.MarkedAcceptanceBridge
import SFTDimension.PreparedFullShiftMarked

/-! Exact marked conclusion of the current preparation program. The phase and normalized fixed-rank algebra apply to the supplied Compatible U. -/
namespace SFTDimension.PreparedActualExistence
open Lean.Grind Semiring Std AnalyticMatrix AbsoluteFinalBridge
open Rectangle CommonHubMatching PhaseSupply PeriodicAction
open SeriesDeterminant MarkedBorder StableFactorInverse StabilizedPaidShape
open Bipartite
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}

/-- This strengthens the singleton branch from an unmarked conjugacy
to the exact matrix, so a prescribed dimension map is also available. -/
theorem cutoff_false_dim (pa : Primitive A) (h : MissingPeriod.hasCutoff A=false) :
    d=1 := by
  have lower := pa.1
  have upper : d≤1 := by
    by_cases large : 1<d
    · simp [MissingPeriod.hasCutoff,large] at h
    · omega
  omega

theorem cutoff_false_full {M : SFTDimension.Mat 1 1} (pa : Primitive M)
    (h : MissingPeriod.hasCutoff M=false) : M=Little.full 1 := by
  let k := mult M 0 0
  have small : k≤1 := by
    apply Nat.le_of_not_gt
    intro bad
    have big : 1<mult M 0 0 := by exact bad
    have yes : MissingPeriod.hasCutoff M=true := by
      rw [MissingPeriod.hasCutoff,Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨0,List.mem_finRange _,decide_eq_true big⟩)
    rw [yes] at h
    contradiction
  have e : M=Little.full k := FullRange.scalar M
  obtain ⟨_,n,hp,hn⟩:=pa
  have powerpos : 0<mult (M.pow n) 0 0 := by
    unfold mult
    have t:=hn 0 0
    omega
  rw [e,Little.full_power] at powerpos
  have kp : 0<k := by
    by_cases kz : k=0
    · rw [kz,Nat.zero_pow hp] at powerpos
      omega
    · omega
  rw [e,show k=1 by omega]

/-- Every compatible marked comparison, at time one, subject only to the
same scalar root-factor hypotheses as archived first_root and verification
of MarkedActualPrepare's physical closure. -/
theorem marked_root (U : SFTDimension.Iso A B) (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K) {ρ : K} {f : Nat→K} (rp : 0<ρ) (factor : StableFactorization ρ f)
    (eq : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (feas : Signed.Compatible U) : Path A B U.act := by
  cases na : MissingPeriod.hasCutoff A
  · have nb : MissingPeriod.hasCutoff B=false := (cutoff_equal U pa pb).symm.trans na
    have hd := cutoff_false_dim pa na
    have he := cutoff_false_dim pb nb
    subst d
    subst e
    have a := cutoff_false_full pa na
    have b := cutoff_false_full pb nb
    subst A
    subst B
    exact FullRange.surjective (by decide : 0<1) U
  · have nb : MissingPeriod.hasCutoff B=true := (cutoff_equal U pa pb).symm.trans na
    obtain ⟨t,rt,ft⟩ := StableFactorBeyond.beyond rp factor
    have eig := PrimitiveRootEigen.eigen_exists A arch pa rp (by grind) ft eq
    obtain ⟨R⟩ := general_prepared_rich pa pb na nb U
    obtain ⟨T,all⟩ := prepare_marked R.P U pb (ArchFloor.floor arch) arch eig rp rt ft eq
    have supply (v : T.PhaseChoice) : Nonempty (T.Candidate v) := by
      obtain ⟨J,_⟩:=all v
      exact ⟨J⟩
    -- Choose a stable phase for *all* its candidates, then select the
    -- specific witness and the corresponding marked finishing implication.
    obtain ⟨v,hv⟩:=stable_phase R T U feas supply
    obtain ⟨J,close⟩:=all v
    obtain ⟨c⟩:=J.highComparison U
    have abs : AbsoluteFixedBridge.NormalizedAtRank (quad T.Q.Y.rank) :=
      normalized_atRank_five (Nat.le_trans (by decide : 5 ≤ 20) (quad_twenty R T))
    obtain ⟨F,tr⟩:=close (J.accepts_high_normalized U abs c (hv J c))
    obtain ⟨G,trackG,_⟩:=tr
    exact path_iff_traversal.mpr ⟨G,trackG⟩

theorem marked_root_range (U : SFTDimension.Iso A A)
    (pa : Primitive A) (arch : Arch K) {ρ : K} {f : Nat→K}
    (rp : 0<ρ) (factor : StableFactorization ρ f)
    (eq : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f) :
    InImage U ↔ Signed.Compatible U :=
  ⟨fun p=>Signed.path_compatible (U:=U) p,marked_root U pa pa arch rp factor eq⟩

theorem marked_root_full_supply (U : SFTDimension.Iso A B)
    (pa : Primitive A) (pb : Primitive B) (arch : Arch K) {ρ : K} {f : Nat→K}
    (rp : 0<ρ) (factor : StableFactorization ρ f)
    (eq : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (full : TwoVertex.FullSupply A) : Path A B U.act :=
  marked_root U pa pb arch rp factor eq (TwoVertex.feasible full (OrbitCount.covers A) _)

/-- Pair-local exact decision for one presented map. This does not
use a packet or a lag bound for any *other* dimension isomorphisms. -/
theorem marked_root_screen_iff (pa : Primitive A) (pb : Primitive B)
    (arch : Arch K) {ρ : K} {f : Nat→K}
    (rp : 0<ρ) (factor : StableFactorization ρ f)
    (eq : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f)
    (s : Signed.Effective.Data A B) :
    CosetLag.pass s=true ↔ Path A B s.iso.act := by
  rw [CosetLag.pass_iff pa pb]
  exact ⟨marked_root s.iso pa pb arch rp factor eq,
    fun p=>Signed.path_compatible (U:=s.iso) p⟩

#print axioms marked_root
#print axioms marked_root_range
#print axioms marked_root_full_supply
#print axioms marked_root_screen_iff
end SFTDimension.PreparedActualExistence

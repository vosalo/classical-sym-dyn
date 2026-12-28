import SFTDimension.WeightedTableDet
import SFTDimension.JointRetimedPaid
import SFTDimension.StableFactorInverse

/-! The exact old capped determinant, including the retimed right cap
and the actual paid boards, is the original determinant. These lemmas
concern supplied within-shift recodings; they do not supply a conjugacy
between the different original matrices. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {c E m N : Nat} {X : State c} {v : Fin c} {W : Fin X.rank→Nat}
variable (P : Prepared X v W E m N)

theorem Prepared.old_det :
    det (MarkedBorder.logicalPresentation (K:=K) P.old)=
      det (MarkedBorder.logicalPresentation X.table) := by
  obtain ⟨f,_⟩ := P.oldReach
  exact (WeightedTableDet.invariant X.good P.oldGood X.finite P.oldFinite f).symm

theorem Prepared.padded_old_det :
    det (MarkedBorder.logicalPresentation (K:=K) (RankTiling.pad P.old (rank X.rank m)))=
      det (MarkedBorder.logicalPresentation X.table) :=
  (WeightedTableDet.pad_invariant P.oldGood P.oldFinite (old_le X.rank m)).trans
    (P.old_det (K:=K))

theorem Prepared.target_det :
    det (MarkedBorder.logicalPresentation (K:=K) P.table)=
      det (MarkedBorder.logicalPresentation X.table) := by
  obtain ⟨f,_⟩ := P.targetReach
  exact (WeightedTableDet.invariant X.good P.targetGood X.finite P.targetFinite f).symm

#print axioms Prepared.padded_old_det
#print axioms Prepared.target_det
end
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.CommonHubMatching
open Rectangle CoreSchedule HubPaddingSupply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ReturnRenewal PrepaidPorts.Board Retiming RichExtract MarkedBorder
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

theorem UnitChart.unit_table_eq {G : Graph} {q : Nat} (C : UnitChart G q) :
    C.table=ShortCycleTable.unit C.matrix := by
  funext j
  unfold UnitChart.table ShortCycleTable.unit
  rw [C.matrix_mult]

variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
variable (P : PreparedPair A B)

theorem PreparedPair.left_det :
    det (MarkedBorder.logicalPresentation (K:=K) P.C.table)=
      det (MarkedBorder.logicalPresentation (ShortCycleTable.unit A)) := by
  rw [UnitChart.unit_table_eq]
  exact (WeightedTableDet.unit_invariant P.dimA).symm

theorem PreparedPair.right_det :
    det (MarkedBorder.logicalPresentation (K:=K) P.D.table)=
      det (MarkedBorder.logicalPresentation (ShortCycleTable.unit B)) := by
  rw [UnitChart.unit_table_eq]
  exact (WeightedTableDet.unit_invariant P.dimB).symm

variable {c h n t Nmenu E m N : Nat} {o : Fin c}
variable (Q : RichExtract.AlignedPair c o h n n E t E t Nmenu (2*m) P.f)
variable {Z : Counts Q.Y.rank} (zg : Good Z) (zf : IsolateShort.FiniteTable Z)
variable (f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table))
variable (g : RankTiling.Iso (lab P.D.table) (lab Q.right))
variable (j : Conj Q.right Z)
variable {D W : Fin Q.Y.rank→Nat}
variable {r s M S x : K}
variable (L : Witness Q.Y o D W E m N r s M S x)
variable (R : Witness (State.retable Q.Y Z zg zf) o D W E m N r s M S x)

include f in
theorem PreparedPair.left_old_det :
    det (MarkedBorder.logicalPresentation (K:=K) (RankTiling.pad L.P.old (rank Q.Y.rank m)))=
      det (MarkedBorder.logicalPresentation (ShortCycleTable.unit A)) := by
  exact L.P.padded_old_det.trans
    ((WeightedTableDet.invariant P.C.good Q.Y.good P.C.finite Q.Y.finite f).symm.trans P.left_det)

include g j in
theorem PreparedPair.right_old_det :
    det (MarkedBorder.logicalPresentation (K:=K) (RankTiling.pad R.P.old (rank Q.Y.rank m)))=
      det (MarkedBorder.logicalPresentation (ShortCycleTable.unit B)) := by
  exact R.P.padded_old_det.trans
    ((WeightedTableDet.invariant P.D.good zg P.D.finite zf (g.comp (RankTiling.Iso.ofSame j))).symm.trans P.right_det)

include f g j in
/-- Any common Perron factorization on the original finite matrix
presents that exact same factorization on the real capped board, not
just a finite Taylor approximation. The existence of the initial
spectral factorization and the compatible radius are separate tasks. -/
theorem PreparedPair.old_factors (U : SFTDimension.Iso A B) (ρ : K) (f0 : Nat→K)
    (detA : det (MarkedBorder.logicalPresentation (K:=K) (ShortCycleTable.unit A))=
      StableFactorInverse.normalized ρ f0) :
    (det (MarkedBorder.logicalPresentation (K:=K) (RankTiling.pad L.P.old (rank Q.Y.rank m)))=
      StableFactorInverse.normalized ρ f0) ∧
    (det (MarkedBorder.logicalPresentation (K:=K) (RankTiling.pad R.P.old (rank Q.Y.rank m)))=
      StableFactorInverse.normalized ρ f0) := by
  constructor
  · rw [P.left_old_det Q f L,detA]
  · rw [P.right_old_det Q zg zf g j R,←WeightedTableDet.unit_invariant (K:=K) U,detA]

#print axioms PreparedPair.old_factors
end
end SFTDimension.CommonHubMatching

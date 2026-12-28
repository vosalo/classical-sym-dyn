import SFTDimension.PhaseSupplyInventory
import SFTDimension.RankBlockChart
import SFTDimension.PreparedActualCorollaries

/-! The exact original points underneath both sides of the extracted
board, and under the selected old cap charts. -/
namespace SFTDimension.PreparedActualExistence
open Rectangle Retiming CoreSchedule MergeRouteAction CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
open UnitPhase PrivateUnit WeightedTableDet PreparedOldLinks
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B}
namespace Skeleton
variable (T : Skeleton P K)

abbrev leftUnit : RankTiling.Iso (lab (ShortCycleTable.unit P.C.matrix)) (lab T.Q.Y.table) := by
  let route := T.leftFrom
  rw [UnitChart.unit_table_eq] at route
  exact route

abbrev rightUnit : RankTiling.Iso (lab (ShortCycleTable.unit P.D.matrix)) (lab T.Q.right) := by
  let route := T.rightFrom
  rw [UnitChart.unit_table_eq] at route
  exact route

def rawLeft : RankTiling.Iso (Rectangle.unit A (Nat.le_refl m)) (lab T.Q.Y.table) :=
  (RankTiling.ofBlock P.forwardA).comp ((PhaseSupply.unitNames P.C.matrix).comp T.leftUnit)
def rawRight : RankTiling.Iso (Rectangle.unit B (Nat.le_refl n)) (lab T.Q.right) :=
  (RankTiling.ofBlock P.forwardB).comp ((PhaseSupply.unitNames P.D.matrix).comp T.rightUnit)

end Skeleton

open Skeleton
variable {T : Skeleton P K} {v : T.PhaseChoice}
namespace Skeleton.Candidate
variable (J : T.Candidate v)

private theorem cast_comp {q r s : Nat} {X X' : Counts q} {Y : Counts r} {Z : Counts s}
    (eq : X=X') (f : RankTiling.Iso (lab X) (lab Y)) (g : RankTiling.Iso (lab Y) (lab Z)) :
    (show RankTiling.Iso (lab X') (lab Y) by have r := f; rw [eq] at r; exact r).comp g =
    (show RankTiling.Iso (lab X') (lab Z) by have r := f.comp g; rw [eq] at r; exact r) := by
  cases eq
  rfl

theorem leftUnitCap : T.leftUnit.comp J.leftCap =
    (show RankTiling.Iso (lab (ShortCycleTable.unit P.C.matrix)) (lab J.L.P.old) by
      let route := T.leftFrom.comp J.leftCap
      rw [UnitChart.unit_table_eq] at route
      exact route) :=
  cast_comp (UnitChart.unit_table_eq P.C) T.leftFrom J.leftCap

theorem rightUnitCap : (T.rightUnit.comp (.ofSame J.recut)).comp J.rightCap =
    (show RankTiling.Iso (lab (ShortCycleTable.unit P.D.matrix)) (lab J.R.P.old) by
      let route := (T.rightFrom.comp (.ofSame J.recut)).comp J.rightCap
      rw [UnitChart.unit_table_eq] at route
      exact route) := by
  rw [cast_comp (UnitChart.unit_table_eq P.D) T.rightFrom (.ofSame J.recut),
    cast_comp (UnitChart.unit_table_eq P.D) (T.rightFrom.comp (.ofSame J.recut)) J.rightCap]

private theorem unitStarts {q : Nat} {M : Mat q q} (x : Point M) :
    UnitPhase.starts (PrivateUnit.toSeq (unitData M).V (unitData M).N ((ShortCycleTable.unitIso M).act x)) =
      (PhaseSupply.unitNames M).act (Rectangle.graph x) := by
  change UnitPhase.starts (PrivateUnit.toSeq _ _ (PrivateUnit.toPoint _ _ (ShortCycleTable.toSequence x)))=_
  rw [PrivateUnit.seq_point]
  funext i a
  apply propext
  change ShortCycleTable.asPhase (x.word i)=UnitPhase.first _ a ↔ x.word i=ShortCycleTable.asArrow a
  constructor
  · intro h
    have e := congrArg ShortCycleTable.fromPhase h
    rw [ShortCycleTable.from_asPhase] at e
    exact e
  · intro h
    rw [h]
    apply UnitPhase.Phase.ext
    · exact ShortCycleTable.letter_arrow a
    · rfl

theorem chartBlock_starts {q r : Nat} {M : Mat q q} {C : Counts r}
    (b : BlockIso A M) (D : Data (lab C))
    (p : RankTiling.Iso (lab (ShortCycleTable.unit M)) (lab C)) (x : Point A) :
    UnitPhase.starts (PrivateUnit.toSeq D.V D.N ((chartBlock b D p).act x)) =
      p.act ((PhaseSupply.unitNames M).act (Rectangle.graph (b.act x))) := by
  unfold chartBlock
  change UnitPhase.starts (PrivateUnit.toSeq D.V D.N
    (PrivateUnit.toPoint D.V D.N (RankTiling.phaseLift p
      (PrivateUnit.toSeq (unitData M).V (unitData M).N ((ShortCycleTable.unitIso M).act (b.act x))))))=_
  rw [PrivateUnit.seq_point,RankTiling.phaseLift_starts,unitStarts]

theorem left_starts (x : Point A) :
    UnitPhase.starts (PrivateUnit.toSeq J.DL.V J.DL.N (J.IA.block.act x)) =
      J.leftCap.act (T.rawLeft.act (Rectangle.graph x)) := by
  let r : RankTiling.Iso (lab (ShortCycleTable.unit P.C.matrix)) (lab J.L.P.old) := by
    let route := T.leftFrom.comp J.leftCap
    rw [UnitChart.unit_table_eq] at route
    exact route
  have er : T.leftUnit.comp J.leftCap = r := J.leftUnitCap
  have eblock : J.IA.block = chartBlock P.forwardA J.DL r := by
    unfold IA PreparedOldLinks.leftLink
    rfl
  rw [eblock]
  rw [chartBlock_starts]
  rw [←er]
  change _=J.leftCap.act (T.leftUnit.act ((PhaseSupply.unitNames P.C.matrix).act
    ((RankTiling.ofBlock P.forwardA).act (Rectangle.graph x))))
  rw [RankTiling.ofBlock_graph]
  rfl

theorem right_starts (x : Point B) :
    UnitPhase.starts (PrivateUnit.toSeq J.DR.V J.DR.N (J.IB.block.act x)) =
      J.rightCap.act (J.recut.act (T.rawRight.act (Rectangle.graph x))) := by
  let r : RankTiling.Iso (lab (ShortCycleTable.unit P.D.matrix)) (lab J.R.P.old) := by
    let route := (T.rightFrom.comp (.ofSame J.recut)).comp J.rightCap
    rw [UnitChart.unit_table_eq] at route
    exact route
  have er : (T.rightUnit.comp (.ofSame J.recut)).comp J.rightCap = r := J.rightUnitCap
  have eblock : J.IB.block = chartBlock P.forwardB J.DR r := by
    unfold IB PreparedOldLinks.rightLink
    rfl
  rw [eblock]
  rw [chartBlock_starts]
  rw [←er]
  change _=J.rightCap.act (J.recut.act (T.rightUnit.act ((PhaseSupply.unitNames P.D.matrix).act
    ((RankTiling.ofBlock P.forwardB).act (Rectangle.graph x)))))
  rw [RankTiling.ofBlock_graph]
  rfl

#print axioms left_starts
#print axioms right_starts
end Skeleton.Candidate
end
end SFTDimension.PreparedActualExistence

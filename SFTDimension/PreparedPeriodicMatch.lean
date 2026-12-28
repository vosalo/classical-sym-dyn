import SFTDimension.PreparedRawCharts
import SFTDimension.PeriodicComparisonTransport
import SFTDimension.PreparedStableReadout

/-! Actual, not formal polynomial, periodic matchings of a supplied prepared
pair. No inter-shift block code is used. -/
namespace SFTDimension.PreparedActualExistence
open Rectangle Retiming CoreSchedule MergeRouteAction CommonHubMatching
open Lean.Grind Semiring Std AnalyticMatrix
open UnitPhase PrivateUnit WeightedTableDet PreparedOldLinks
open Periodic PeriodicAction OrbitCount Signed.Countdown.IsoRelative
open PhysicalCountdown.TableChart
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {m n : Nat} {A : Mat m m} {B : Mat n n}
variable {P : PreparedPair A B} {T : Skeleton P K} {v : T.PhaseChoice}
namespace Skeleton.Candidate
variable (J : T.Candidate v) (U : SFTDimension.Iso A B)

def matchHeight : Nat := max J.DL.bound J.DR.bound+1
theorem matchHeight_pos : 0<J.matchHeight := by unfold matchHeight;omega
theorem matchHeight_left : J.DL.bound<J.matchHeight := by unfold matchHeight;omega
theorem matchHeight_right : J.DR.bound<J.matchHeight := by unfold matchHeight;omega

def chartMatch : System (count J.DL.graph) :=
    matchSystem J.DL J.DR J.matchHeight_left J.matchHeight_right J.matchHeight_pos (J.I U)

theorem chartMatch_commutes (j : Nat) : Commutes (J.chartMatch U j) := match_commutes _ _ _ _ _ _ j

def canonicalMatch : System (count A) :=
    transportedMatch J.IA.block J.IB.block (Signed.same_counts (J.I U)) (J.chartMatch U)

theorem canonicalMatch_commutes (j : Nat) : Commutes (J.canonicalMatch U j) :=
    transportedMatch_commutes _ _ _ _ (J.chartMatch_commutes U) j

theorem canonicalMatch_cost {j : Nat} (hj : 0<j) :
    sg (J.canonicalMatch U) j=Signed.chi U j ↔ sg (J.chartMatch U) j=Signed.chi (J.I U) j :=
  transportedMatch_cost _ _ _ _ U J.IA.iso J.IB.iso J.IA.tracks J.IB.tracks (J.chartMatch_commutes U) hj

private theorem maps_same {q : Nat} {X Y : Counts q} {x : Words X} {y : Words Y}
    (tx : Tiled (lab X) x) (ty : Tiled (lab Y) y) (maps : Maps x y) : Same x y := by
  refine ⟨maps,?_⟩
  intro j b hb
  obtain ⟨i,a,ha,lo,hi⟩:=tx.cover j
  obtain ⟨c,hc,he,hn⟩:=maps i a ha
  have p := b.edge.pos
  rcases ty.sep hc hb with ⟨rfl,rfl⟩|h|h
  · exact ⟨a,ha,he.symm,hn.symm⟩
  · change i+c.edge.len ≤ j at h
    rw [he] at h
    change j<i+a.edge.len at hi
    omega
  · change j+b.edge.len≤i at h
    omega

theorem canonicalMatch_literal {j : Nat} (hj : j≤2*T.b₂) (x : Index A j) :
    Retiming.Same
      (J.leftCap.act (T.rawLeft.act (Rectangle.graph (decode A j x).val)))
      (J.rightCap.act (J.recut.act (T.rawRight.act (Rectangle.graph (decode B j
        (reindex (congrFun (Signed.same_counts U) j) ((J.canonicalMatch U j).act x))).val)))) := by
  let y := reindex (congrFun (Signed.same_counts U) j) ((J.canonicalMatch U j).act x)
  have he := matches_low J.DL J.DR J.matchHeight_left J.matchHeight_right J.matchHeight_pos (J.I U)
    J.matching_short hj (image J.IA.block j x)
  change MatchStarts J.DL J.DR (decode J.DL.graph j (image J.IA.block j x)).val
    (decode J.DR.graph j (reindex (congrFun (Signed.same_counts (J.I U)) j) ((J.chartMatch U j).act (image J.IA.block j x)))).val at he
  have hy : J.IB.block.act (decode B j y).val = (decode J.DR.graph j
    (reindex (congrFun (Signed.same_counts (J.I U)) j) ((J.chartMatch U j).act (image J.IA.block j x)))).val :=
    transportedMatch_decode J.IA.block J.IB.block _ _ (Signed.same_counts U) j x
  rw [decode_image,←hy] at he
  unfold MatchStarts at he
  rw [J.left_starts,J.right_starts] at he
  apply maps_same _ _ he
  · exact J.leftCap.good (T.rawLeft.good (tiled _ _))
  · exact J.rightCap.good (J.recut.good (T.rawRight.good (tiled _ _)))

#print axioms canonicalMatch_cost
#print axioms canonicalMatch_literal
end Skeleton.Candidate
end
end SFTDimension.PreparedActualExistence

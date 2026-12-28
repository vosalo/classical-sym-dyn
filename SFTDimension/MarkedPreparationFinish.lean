import SFTDimension.MarkedQuotientCharts
import SFTDimension.PreparedActualExistence
/-! Remove exactly the preparation links used by the
accepted comparison, not arbitrary preparation witnesses. -/
namespace SFTDimension.PreparedActualExistence.Skeleton.Candidate
open Lean.Grind Semiring Std AnalyticMatrix
open PeriodicAction
open Rectangle CommonHubMatching MarkedQuotientCharts
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
 {P : PreparedPair A B} {T : Skeleton P K} {v : T.PhaseChoice}
 (J : T.Candidate v) (I : SFTDimension.Iso A B)

theorem finish_marked (F : BlockIso J.DL.graph J.DR.graph) (tr : Tracks (J.I I).act F.act) :
    ∃ G : BlockIso A B, Tracks I.act G.act := by
  exact ⟨J.IA.block.thenIso (F.thenIso J.IB.block.flip),
    same_preparation J.IA.block J.IB.block I J.IA.iso J.IB.iso J.IA.tracks J.IB.tracks F tr⟩
#print axioms finish_marked
end SFTDimension.PreparedActualExistence.Skeleton.Candidate

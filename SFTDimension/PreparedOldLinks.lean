import SFTDimension.PreparedClosureBudgets

/-! Read the actual ordered dimension actions of the chosen within-shift
preparation routes. The normalized quotient map for an inter-shift
comparison is the original U conjugated by these links, not an arbitrary
isomorphism of the two capped dimension triples. -/
namespace SFTDimension.PreparedOldLinks
open Rectangle CoreSchedule CommonHubMatching MergeRouteAction WeightedTableDet
open Retiming RichExtract PrepaidPorts.Board PeriodicAction
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ReturnRenewal MarkedBorder
open Whitehead PresentationModel Precision Stream Interpolate CrossPresentationDefect
open StableFactorInverse
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {d n z : Nat} {A : Mat d d} {T : Counts n}

structure Linked (A : Mat d d) (D : Data (lab T)) where
  block : BlockIso A D.graph
  iso : SFTDimension.Iso A D.graph
  tracks : Tracks iso.act block.act

/-- The block map comes from the actual original-to-unit-chart map,
followed by the actual table recoding on the time-one private subdivision. -/
def chartBlock {C : Mat z z} (b : BlockIso A C)
    (D : Data (lab T)) (f : RankTiling.Iso (lab (ShortCycleTable.unit C)) (lab T)) : BlockIso A D.graph :=
  b.thenIso ((ShortCycleTable.unitIso C).thenIso
    (RankTiling.privateIso (unitData C).V (unitData C).N D.V D.N f (unitData C).bound D.bound (unitData C).extra D.extra))

def link {C : Mat z z} (b : BlockIso A C)
    (D : Data (lab T)) (f : RankTiling.Iso (lab (ShortCycleTable.unit C)) (lab T)) : Linked A D := by
  let blk := chartBlock b D f
  let I := TrackedWindows.all_traversal blk
  exact ⟨blk,Classical.choose I,Classical.choose_spec I⟩

@[simp] theorem link_block {C : Mat z z} (b : BlockIso A C)
    (D : Data (lab T)) (f : RankTiling.Iso (lab (ShortCycleTable.unit C)) (lab T)) :
    (link b D f).block=chartBlock b D f := rfl

variable {e : Nat} {B : Mat e e} (P : PreparedPair A B)
variable {c h n E t Nmenu m N : Nat} {o : Fin c}
variable (Q : RichExtract.AlignedPair c o h n n E t E t Nmenu (2*m) P.f)
variable {Z : Counts Q.Y.rank} (zg : Good Z) (zf : IsolateShort.FiniteTable Z)
variable (f : RankTiling.Iso (lab P.C.table) (lab Q.Y.table))
variable (g : RankTiling.Iso (lab P.D.table) (lab Q.right))
variable (j : Conj Q.right Z)
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {D W : Fin Q.Y.rank→Nat} {r s M S x a b e0 y : K}
variable (L : SmallWitness Q.Y o D W E m N r s M S x a b e0 y)
variable (R : SmallWitness (State.retable Q.Y Z zg zf) o D W E m N r s M S x a b e0 y)

/-- These are the unpadded actual original-rank caps consumed by the
accepted-comparison compiler. -/
def leftLink (u : RankTiling.Iso (lab Q.Y.table) (lab L.P.old)) : Linked A (finiteData L.P.old L.P.oldFinite) := by
  let route := f.comp u
  rw [UnitChart.unit_table_eq] at route
  exact link P.forwardA (finiteData L.P.old L.P.oldFinite) route

def rightLink (v : RankTiling.Iso (lab Z) (lab R.P.old)) : Linked B (finiteData R.P.old R.P.oldFinite) := by
  let route := (g.comp (RankTiling.Iso.ofSame j)).comp v
  rw [UnitChart.unit_table_eq] at route
  exact link P.forwardB (finiteData R.P.old R.P.oldFinite) route

include f in
theorem left_det : det (logicalPresentation (K:=K) L.P.old)=det (logicalPresentation (ShortCycleTable.unit A)) :=
  L.P.old_det.trans ((WeightedTableDet.invariant P.C.good Q.Y.good P.C.finite Q.Y.finite f).symm.trans P.left_det)

include g j in
theorem right_det : det (logicalPresentation (K:=K) R.P.old)=det (logicalPresentation (ShortCycleTable.unit B)) :=
  R.P.old_det.trans ((WeightedTableDet.invariant P.D.good zg P.D.finite zf (g.comp (RankTiling.Iso.ofSame j))).symm.trans P.right_det)

include f g j in
theorem old_factors (U : SFTDimension.Iso A B) (ρ : K) (f0 : Nat→K)
    (dt : det (logicalPresentation (K:=K) (ShortCycleTable.unit A))=normalized ρ f0) :
    det (logicalPresentation (K:=K) L.P.old)=normalized ρ f0 ∧
    det (logicalPresentation (K:=K) R.P.old)=normalized ρ f0 := by
  exact ⟨(left_det P Q f L).trans dt,(right_det P Q zg zf g j R).trans ((WeightedTableDet.unit_invariant U).symm.trans dt)⟩

variable {p q : Nat} {X Y : Counts p}

/-- The actual ordered quotient comparison induced from U by two
specified within-shift tracked recodings. -/
def transported {DX : Data (lab X)} {DY : Data (lab Y)}
    (T : Linked A DX) (V : Linked B DY) (U : SFTDimension.Iso A B) :
    SFTDimension.Iso DX.graph DY.graph := (T.iso.flip.thenIso U).thenIso V.iso

#print axioms link
#print axioms old_factors
end
end SFTDimension.PreparedOldLinks

import SFTDimension.MarkedPaidLink
import SFTDimension.RetimingReturnWords

/-! Real cut witnesses on actual reserved boards and
the dimension action of the *named* isolated-vertex padding. -/
namespace SFTDimension.MarkedCyclePadding
open Rectangle Rectangle.Positive MergeRouteAction UnitPhase PrivateUnit
open Whitehead PresentationModel Stream FreePolynomialMatrix WeightedPresentation
open WeightedTableDet MarkedQuotientPadding MarkedQuotientCharts
open MarkedQuotientComposition PlaqueAction
open ReturnPathMass hiding Path
open WeightedBasedTiling
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
set_option linter.unusedSectionVars false

variable {d n : Nat} {A : Counts d}

theorem cut_from_cycle (D : Data (lab A)) {i : Fin d}
    (w : List (Letter A)) (closed : Walk i i w)
    (pos : 0 < ReturnPathMass.length w) (k : Int) :
    ∃ (x : Point D.graph) (a : Letter A),
      starts (toSeq D.V D.N x) k a ∧ a.edge.src=i := by
  let L:=ReturnPathMass.length w
  let p : WeightedWalkCount.Paths A i i L := ⟨w,closed,rfl⟩
  let B:=WeightedBasedTiling.basedTiling pos p
  let Y:=Retiming.shift B.val (-k)
  have h : Tiled (lab A) Y := Retiming.shift_tiled B.property.1 (-k)
  let x:=toPoint D.V D.N (fromStarts h)
  obtain ⟨a,ha,hs⟩ := B.property.2.2
  refine ⟨x,a,?_,hs⟩
  change starts (toSeq D.V D.N (toPoint D.V D.N (fromStarts h))) k a
  rw [seq_point,starts_from]
  change B.val (k+ -k) a
  rw [show k + -k = 0 by omega]
  exact ha

theorem two_edge_cut (D : Data (lab A)) (i j : Fin d) (p q : Nat)
    (a : 0<A ⟨i,j,p⟩) (b : 0<A ⟨j,i,q⟩) (k : Int) :
    ∃ (x : Point D.graph) (a : Letter A),
      starts (toSeq D.V D.N x) k a ∧ a.edge.src=i := by
  let w : List (Letter A):=[⟨⟨i,j,p⟩,0,a⟩,⟨⟨j,i,q⟩,0,b⟩]
  exact cut_from_cycle D w (by simp [w,Walk]) (by simp [w,ReturnPathMass.length]; omega) k

theorem star_cover (D : Data (lab A)) (o v : Fin d) (ne : v≠o)
    (edges : ∀ i,i≠o→∃ p q,0<A ⟨i,o,p⟩ ∧ 0<A ⟨o,i,q⟩) :
    D.CutCover := by
  intro k i
  by_cases e : i=o
  · subst i
    obtain ⟨p,q,a,b⟩ := edges v ne
    exact two_edge_cut D o v q p b a k
  · obtain ⟨p,q,a,b⟩ := edges i e
    exact two_edge_cut D i o p q a b k

/-- All merged supplier vertices have cuts, without assuming any
short loop at each vertex. -/
theorem supplierCover {J : Layout d} {R : Counts d} (r : J.Reserves R)
    (D : Data (lab (J.table R))) : D.CutCover := by
  apply star_cover D J.s J.r J.distinct.symm
  intro i ne
  exact ⟨J.seed i,J.duration i-1,r.ready.seed i ne,(r.exit i ne).2⟩

/-- The actual fine split also has cuts, as the merged-table cuts can
be pulled back through the very same bridge expansion. -/
theorem splitCover {J : Layout d} {R : Counts d} (r : J.Reserves R)
    (D : Data (lab (J.split R))) (Y : Data (lab (J.table R))) :
    D.CutCover :=
  Data.elementary_row_cover_backwards (c:=⟨J.bridge,0,r.link⟩) D Y r.fine_good J.distinct (supplierCover r Y)

open PrepaidPorts.Board in
theorem oldCover {c E m N : Nat} {X : CoreSchedule.State c} {v : Fin c}
    {W : Fin X.rank→Nat} (p : Prepared X v W E m N)
    (v' : Fin X.rank) (ne : v'≠X.hub v)
    (D : Data (lab p.old)) : D.CutCover := by
  apply star_cover D (X.hub v) v' ne
  intro i ni
  exact ⟨E+W i,E,by rw [p.oldExit i ni];omega,by rw [p.oldEntrance i ni];omega⟩

open PrepaidPorts.Board in
theorem paidCover {c E m N : Nat} {X : CoreSchedule.State c} {v : Fin c}
    {W : Fin X.rank→Nat} (p : Prepared X v W E m N)
    (v' : Fin X.rank) (ne : v'≠X.hub v)
    (D : Data (lab p.table)) : D.CutCover := by
  let le:=old_le X.rank m
  apply star_cover D (srcHub (X.hub v)) (inc le v')
    (fun z=>ne (RankTiling.inc_inj le z))
  intro i ni
  obtain ⟨a,b⟩:=p.connector_exact i ni
  exact ⟨E+weights (m:=m) (X.hub v) W i,E,by rw [b];omega,by rw [a];omega⟩

section RankPadding
open RankTiling
variable (le : d≤n) (D : Data (lab A)) (J : Data (lab (RankTiling.pad A n)))
abbrev code := MarkedPaidGridCuts.paddingBlock le D J

/-- Padded quotient at a physically unchanged time-one code. This is
stronger than determinant invariance: every coefficient is retained. -/
theorem padding_carries (h : D.CutCover) :
    Carries ((quotientMap D).comp (project (inc le))) (quotientMap J)
      (dimHom (canonical (code le D J)) (canonical_morphism _)) (Hom.ident (Free n)) := by
  have eq : (quotientMap J).comp (Hom.ident (Free n)) =
      (dimHom (canonical (code le D J)) (canonical_morphism _)).comp
        ((quotientMap D).comp (project (inc le))) := by
    apply (basis (Z n)).unique
    intro i
    change quotientMap J (gen i)=canonical (code le D J) (quotientMap D (project (inc le) (gen i)))
    by_cases q : ∃ j,inc le j=i
    · obtain ⟨j,rfl⟩ := q
      rw [project_gen_inside _ (RankTiling.inc_inj le),
        show quotientMap J (gen (inc le j))=J.gen 0 (inc le j) from quotient_origin J _,
        show quotientMap D (gen j)=D.gen 0 j from quotient_origin D _]
      obtain ⟨x,a,ha,hs⟩ := h 0 j
      rw [←hs]
      exact (MarkedPaidGridCuts.padding_generator le D J x (k:=0) ha).symm
    · rw [project_gen_outside _ _ q, Hom.zero, show quotientMap J (gen i)=J.gen 0 i from quotient_origin J i, (canonical_morphism (code le D J)).zero]
      apply MarkedSupplierOutsplit.no_departure_zero J i
      intro a src
      exact q ⟨⟨i.val,by rw [←src];exact (on_board a).1⟩,Fin.ext rfl⟩
  intro z
  exact congrArg (fun F : Hom (Free n) (limit J.graph)=>F z) eq

def padding_link (h : D.CutCover) :
    Link ((quotientMap D).comp (project (inc le))) (quotientMap J) where
  code:=code le D J
  auto:=⟨Hom.ident _,Hom.ident _,fun _=>rfl,fun _=>rfl⟩
  lifts:=padding_carries le D J h

include le in
/-- The old-coordinate witnesses for the paid grid's padded source. -/
theorem padding_cut (h : D.CutCover) (i : Fin n) (old : i.val<d) :
    ∃ (x : Point J.graph) (a : Letter (RankTiling.pad A n)),
      starts (toSeq J.V J.N x) 0 a ∧ a.edge.src=i := by
  let j : Fin d := ⟨i.val,old⟩
  obtain ⟨x,a,ha,hs⟩ := h 0 j
  refine ⟨(code le D J).act x,tag le a,?_,?_⟩
  · unfold code
    rw [MarkedPaidGridCuts.padding_starts]
    simpa only [padding,untag_tag] using ha
  · change inc le a.edge.src=i
    rw [hs];rfl

#print axioms paidCover
#print axioms splitCover
#print axioms padding_carries
#print axioms padding_cut
end RankPadding
end
end SFTDimension.MarkedCyclePadding

import SFTDimension.PerronTraceEval
import SFTDimension.PreparedDeterminant
import SFTDimension.PerronMinorStable

/-! Exact positive-ray condition on weighted endpoints. The comparison
is a supplied lift of an *ordered dimension isomorphism*. This does
not assume a positive route or a shift conjugacy between endpoints. -/
namespace SFTDimension.PerronTraceEval
open Whitehead PresentationModel Lean.Grind Semiring Std AnalyticMatrix
open Stream FreePolynomialMatrix SeriesInverse SeriesDeterminant PolynomialEval
open Rectangle MergeRouteAction WeightedPresentation WeightedTableDet
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open AddCommMonoid
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Semiring.natCast Ring.intCast
variable {d n : Nat} {ρ : K}
variable {A : SFTDimension.Mat n n} {B C : Counts d}

theorem weighted_endpoint_positive (D : Data (lab B)) (J : Data (lab C))
    (cg : Good C) (o : Fin d) (k l : Nat)
    (bl : 0<B ⟨o,o,k⟩) (cl : 0<C ⟨o,o,l⟩)
    (U : SFTDimension.Iso D.graph J.graph)
    (I : SFTDimension.Iso J.graph A)
    (L : Whitehead.Hom (M d) (M d))
    (lifts : ∀ x,(weighted J).π (L x)=U.act ((weighted D).π x))
    {w : Fin n→K} (wp : ∀ i,0<w i) (ρp : 0<ρ)
    (eig : ∀ x,ρ*rowDot w (A x)=rowDot w x)
    {Z T E : Fin d→Fin d→K}
    (Zev : MatrixEval ρ (MarkedBorder.logicalPresentation (K:=K) C) Z)
    (Tev : MatrixEval ρ (readK (K:=K) L) T)
    (minor : ∀ i j,i≠o→PerronDivision.matMul Z E i j=(if i=j then 1 else 0)) :
    ∀ v, v o=1 → PerronDivision.rowMul v Z=(fun _=>0) →
      0<PerronDivision.rowMul v T o := by
  intro v vn vz
  let τ := (traceHom eig).comp (dimHom I.act I.forward)
  rw [←read_weighted J cg] at Zev
  have p := strict_transport ρp wp eig I ((weighted J).π (gen o))
    (weighted_gen_positive J o) (loop_nonzero J o l cl)
  have q := strict_transport ρp wp eig (U.thenIso I) ((weighted D).π (gen o))
    (weighted_gen_positive D o) (loop_nonzero D o k bl)
  exact normalized_lift_positive (weighted D) (weighted J) (dimHom U.act U.forward) L
    lifts τ o Zev Tev p q v vn
    (PerronRootLift.span_from_minor o Z E v vn vz minor)

#print axioms weighted_endpoint_positive
end
end SFTDimension.PerronTraceEval

namespace SFTDimension.WeightedTableDet
open Rectangle MergeRouteAction
open WeightedPresentation
noncomputable section
variable {d e : Nat} {A : Counts d} {B : Counts e}

/-- Transport the ordered dimension group from any supplied actual
within-shift weighted route, for whatever subdivision names are used
later by the endpoint algebra. -/
theorem ordered_transfer (D : Data (lab A)) (J : Data (lab B))
    (f : RankTiling.Iso (lab A) (lab B)) :
    Nonempty (SFTDimension.Iso D.graph J.graph) := by
  obtain ⟨U,_⟩ := RankTiling.tracked D.V D.N J.V J.N f D.bound J.bound D.extra J.extra
  exact ⟨U⟩

theorem ordered_unit_transfer (M : SFTDimension.Mat d d) (J : Data (lab B))
    (f : RankTiling.Iso (lab (ShortCycleTable.unit M)) (lab B)) :
    Nonempty (SFTDimension.Iso M J.graph) := by
  obtain ⟨V,_⟩ := TrackedWindows.all_traversal (ShortCycleTable.unitIso M)
  let V' : SFTDimension.Iso M (unitData M).graph := V
  obtain ⟨W⟩ := ordered_transfer (unitData M) J f
  exact ⟨V'.thenIso W⟩

#print axioms ordered_unit_transfer
end
end SFTDimension.WeightedTableDet

namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule
open WeightedPresentation WeightedTableDet RankTiling
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
noncomputable section
set_option linter.unusedSectionVars false
variable {c E m N : Nat} {X : State c} {v : Fin c} {W : Fin X.rank→Nat}
variable (P : Prepared X v W E m N)

/-- Early actual paid-loop supply is exactly old padded-loop supply.
No counting of new virtual identity generators is used. -/
theorem Prepared.padded_old_loop {k : Nat} (small : k<2*E+1) :
    RankTiling.pad P.old (rank X.rank m) ⟨srcHub (X.hub v),srcHub (X.hub v),k⟩=
      P.table ⟨srcHub (X.hub v),srcHub (X.hub v),k⟩ := by
  change RankTiling.pad P.old (rank X.rank m)
    (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩)=P.table
    (incEdge (old_le X.rank m) ⟨X.hub v,X.hub v,k⟩)
  rw [pad_old,P.loop_formula,early_products_zero (X:=X) (D:=W) (m:=m) (E:=E) (v:=v) k small,Int.sub_zero]

#print axioms Prepared.padded_old_loop
end
end SFTDimension.PrepaidPorts.Board

namespace SFTDimension.CommonHubMatching
open Rectangle CoreSchedule HubPaddingSupply
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ReturnRenewal PrepaidPorts.Board Retiming RichExtract MarkedBorder
open MergeRouteAction WeightedTableDet
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

variable {d e : Nat} {A : SFTDimension.Mat d d} {B : SFTDimension.Mat e e}
variable (P : PreparedPair A B)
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
theorem PreparedPair.left_old_iso (J : Data (lab (RankTiling.pad L.P.old (rank Q.Y.rank m)))) :
    Nonempty (SFTDimension.Iso A J.graph) := by
  obtain ⟨q,_⟩ := L.P.oldReach
  have v := (f.comp q).comp (RankTiling.padding (old_le Q.Y.rank m))
  rw [UnitChart.unit_table_eq] at v
  obtain ⟨V⟩ := ordered_unit_transfer P.C.matrix J v
  exact ⟨P.dimA.thenIso V⟩

include g j in
theorem PreparedPair.right_old_iso (J : Data (lab (RankTiling.pad R.P.old (rank Q.Y.rank m)))) :
    Nonempty (SFTDimension.Iso B J.graph) := by
  obtain ⟨q,_⟩ := R.P.oldReach
  have v := ((g.comp (RankTiling.Iso.ofSame j)).comp q).comp (RankTiling.padding (old_le Q.Y.rank m))
  rw [UnitChart.unit_table_eq] at v
  obtain ⟨V⟩ := ordered_unit_transfer P.D.matrix J v
  exact ⟨P.dimB.thenIso V⟩

#print axioms PreparedPair.left_old_iso
#print axioms PreparedPair.right_old_iso
end
end SFTDimension.CommonHubMatching

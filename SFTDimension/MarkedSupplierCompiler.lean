import SFTDimension.MarkedScaledTrace
import SFTDimension.MarkedQuotientCharts
import SFTDimension.PaidTableCompiler

/-! Retain the actual right product through the exact
same offset and relative buffer compiler. This stops at the supplier
tables; endpoint charts are handled at the quotient level. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_add sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate AnalyticSpareBounds
open Whitehead PresentationModel MergeRouteAction WeightedTableDet
open MarkedRouteProduct MarkedQuotientPadding
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h C : Nat} {b c e : K} {w : Fin d→Nat}
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem ProtectedHub.scaled_compile_marked (J : Layout d) {R Q : Counts d}
    {A B P : M Int d} {l : List (M Int d)}
    (r : J.Reserves R) (q : J.Reserves Q)
    (hs : H.bridge.src=J.s)
    (start : H.frame A=sub I (adjacency (J.table R)))
    (finish : H.frame B=sub I (adjacency (J.table Q)))
    (route : H.ScaledLogicalMarked w (h+C) A B l P)
    (data : H.ScaledFrame w (supplyFieldWeight (K:=K) J) b c A)
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤e)
    (poly : Polynomial V)
    (supplier : SupplierRow H.bridge.src H.physical (H.frame A))
    (sameS : ∀ p q : Fin 4, V H.bridge.src (H.marked p) = V H.bridge.src (H.marked q))
    (sameR : ∀ p q : Fin 4, V H.bridge.dst (H.marked p) = V H.bridge.dst (H.marked q))
    (near : ∀Z∈l,SourceScaledNear w (h+C) (supplyFieldWeight (K:=K) J) e A Z)
    (offset : ∀i,J.seed i≤w i+C)
    (localBound : ∀j,J.F.threshold 1 0 (J.duration j)<h)
    (hh : 0<h)
    (budget : H.scaledEnvelope (supplyFieldWeight (K:=K) J) b c e w (h+C)≤(supplyFieldWeight (K:=K) J)^C)
    (D : Data (lab (J.table R))) (E : Data (lab (J.table Q))) :
    ∃ (f : Conj (J.table R) (J.table Q)) (G : Hom (Stream.M d) (Stream.M d)),
      FreePolynomialMatrix.read G=transposeM (compose (compose H.Pright P) H.PrightInv) ∧
      Carries (WeightedPresentation.quotientMap D)
        (WeightedPresentation.quotientMap E)
        (dimHom (D.act E f) (D.act_morphism E f)) G := by
  have rp := Preorder.le_of_lt (supplyFieldWeight_pos (K:=K) J)
  have r1 := Preorder.le_of_lt (supplyFieldWeight_lt (K:=K) J)
  obtain ⟨t,coeff,path,mark,_,close⟩ :=
    H.lift_scaled_marked_route route data (by omega) rp r1 bp cp ep poly supplier sameS sameR near
  rw [hs,start,finish] at path
  obtain ⟨f,G,hG,action⟩ := MarkedRouteProduct.offset_field_product (K:=K) J path
    (by omega) r q w offset localBound
    (fun Z hz=>by rw [←start]; exact (close Z hz).delayed)
    (fun Z hz=>by rw [←start]; exact (close Z hz).discount.mono rp budget) D E
  refine ⟨f,G,hG.trans mark,?_⟩
  intro x
  exact (congrArg (fun t : Hom (Stream.M d) (limit E.graph)=>t x) action).symm

#print axioms ProtectedHub.scaled_compile_marked
end SFTDimension.HubChart

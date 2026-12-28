import SFTDimension.SeedScaledPhysicalRoute
import SFTDimension.SeedScaledFieldLegality

/-! The weighted compiler followed by shifted supplier legality. This
is a time-one theorem on actual SFTs, conditional on preparation and
one exact finite logical route having sufficiently small prefixes. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate AnalyticSpareBounds
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h C : Nat} {b c e : K} {w : Fin d→Nat}
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem ProtectedHub.scaled_compile_conjugate (J : Layout d) {R Q : Counts d}
    {i j : Nat} {U : Mat i i} {W : Mat j j} {u : i≤d} {v : j≤d}
    {A B : M Int d} {l : List (M Int d)}
    (src : Move (Rectangle.unit U u) (lab (J.old R)))
    (dst : Move (Rectangle.unit W v) (lab (J.old Q)))
    (r : J.Reserves R) (q : J.Reserves Q)
    (hs : H.bridge.src=J.s)
    (start : H.frame A=sub I (adjacency (J.table R)))
    (finish : H.frame B=sub I (adjacency (J.table Q)))
    (route : H.ScaledLogicalRoute w (h+C) A B l)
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
    (budget : H.scaledEnvelope (supplyFieldWeight (K:=K) J) b c e w (h+C)≤(supplyFieldWeight (K:=K) J)^C) :
    Topology.Conjugate U W := by
  have rp := Preorder.le_of_lt (supplyFieldWeight_pos (K:=K) J)
  have r1 := Preorder.le_of_lt (supplyFieldWeight_lt (K:=K) J)
  obtain ⟨t,path,_,close⟩ := H.lift_scaled_route route data rp r1 bp cp ep poly supplier sameS sameR near
  rw [hs,start,finish] at path
  apply path.offset_field_shifted_conjugate (K:=K) J src dst (by omega) r q w offset localBound
  · intro Z hz
    rw [←start]
    exact (close Z hz).delayed
  · intro Z hz
    rw [←start]
    exact (close Z hz).discount.mono rp budget

#print axioms ProtectedHub.scaled_compile_conjugate
end SFTDimension.HubChart

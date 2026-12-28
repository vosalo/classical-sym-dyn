import SFTDimension.MarkedCyclePadding
import SFTDimension.MarkedRouteDescent
import SFTDimension.PaidAnalyticChart

/-! Concrete common paid chart, including the actual
rank-padding code from the chosen old cap. The nilpotent factor's
polynomial/inverse premises come from the already used analytic charts,
via faithful coefficient readout. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule RankTiling HubPaddingSupply
open Whitehead PresentationModel MergeRouteAction WeightedTableDet
open MarkedQuotientPadding MarkedQuotientComposition MarkedRouteDescent MarkedCyclePadding
open WeightedPresentation FreePolynomialMatrix
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum)
open HubChart AnalyticSpare
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {c E m N : Nat} {X : State c} {v : Fin c} {W : Fin X.rank→Nat}
 {r : {x : K // 0≤x}} {S : K}
variable (p : Prepared X v W E m N)

theorem polynomial_of_cast {d : Nat} {M : M Int d} (h : Polynomial (castMatrix (K:=K) M)) :
    Polynomial M := by
  obtain ⟨j,hj⟩:=h
  refine ⟨j,fun a b k hk=>?_⟩
  apply AnalyticStreamBridge.cast_int_inj (K:=K)
  rw [Ring.intCast_zero]
  exact hj a b k hk

local notation "n" => rank X.rank m
local notation "P0" => sub I (Xblock (m:=m) (X.hub v) E W)
local notation "P1" => add I (Xblock (m:=m) (X.hub v) E W)
local notation "Q0" => add I (Yblock (m:=m) (X.hub v) E)
local notation "Q1" => sub I (Yblock (m:=m) (X.hub v) E)

theorem actual_paid_entrance
    (r1 : r.val≤1) (Sp : 0≤S)
    (sw : sum n (fun j=>r.val^weights (X.hub v) W j)≤S)
    (bound : ∃ k,∀ j,W j≤k)
    (D : Data (lab p.old)) (T : Data (lab p.table))
    (cover : D.CutCover) :
    let P:=leftChart (X.hub v) E W r r1 Sp sw
    ∃ ℓ : Link ((quotientMap D).comp (project (inc (old_le X.rank m)))) (quotientMap T),
      readK (K:=K) ℓ.auto.f=P.f ∧ readK (K:=K) ℓ.auto.g=P.g := by
  intro P
  let Q:=rightChart (m:=m) (X.hub v) E r r1
  obtain ⟨k,bk⟩ := bound
  have lp := leftChart_poly (m:=m) (X.hub v) E W r1 Sp sw k bk
  have rp := rightChart_poly (m:=m) (X.hub v) E r1
  have fcast : castMatrix (K:=K) P0=P.f := by rw [cast_sub,cast_I];rfl
  have gcast : castMatrix (K:=K) P1=P.g := by rw [cast_add,cast_I];rfl
  have qcast : castMatrix (K:=K) Q0=Q.f := by rw [cast_add,cast_I];rfl
  have qicast : castMatrix (K:=K) Q1=Q.g := by rw [cast_sub,cast_I];rfl
  have polyP : Polynomial P0 := polynomial_of_cast (K:=K) (by rw [fcast];exact lp.1)
  have polyInv : Polynomial P1 := polynomial_of_cast (K:=K) (by rw [gcast];exact lp.2.1)
  have polyQ : Polynomial Q0 := polynomial_of_cast (K:=K) (by rw [qcast];exact rp.1)
  have left : compose P1 P0=I := by
    apply castMatrix_injective_field (K:=K)
    rw [cast_comp,gcast,fcast,cast_I]
    exact P.left
  have right : compose P0 P1=I := by
    apply castMatrix_injective_field (K:=K)
    rw [cast_comp,fcast,gcast,cast_I]
    exact P.right
  have qright : compose Q1 Q0=I := by
    apply castMatrix_injective_field (K:=K)
    rw [cast_comp,qicast,qcast,cast_I]
    exact Q.left
  let DA:=finiteData (RankTiling.pad p.old n) (RankTiling.pad_finite p.oldFinite)
  let J:=finiteData p.grid.exitTable (p.grid.exitTable_finite (RankTiling.pad_finite p.oldFinite))
  obtain ⟨α,af,ag⟩ := MarkedPaidLink.paid_link p DA T J polyP polyInv polyQ left right qright
    (fun i old=>padding_cut (old_le X.rank m) D DA cover i old)
  let β := padding_link (old_le X.rank m) D DA cover
  refine ⟨β.comp α,?_,?_⟩
  · change readK (K:=K) (α.auto.f.comp (Hom.ident _))=P.f
    rw [readK_comp,readK_identity,right_id]
    unfold readK; rw [af,fcast]
  · change readK (K:=K) ((Hom.ident _).comp α.auto.g)=P.g
    rw [readK_comp,readK_identity,left_id]
    unfold readK;rw [ag,gcast]

#print axioms actual_paid_entrance
end
end SFTDimension.PrepaidPorts.Board

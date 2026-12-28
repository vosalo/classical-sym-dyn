import SFTDimension.MarkedPaidEntrance
import SFTDimension.MarkedPaidTableCompiler
import SFTDimension.StabilizedPaidShape
import SFTDimension.PaidTableCompiler
import SFTDimension.ActualPaidTrace
import SFTDimension.PaidSupplierUniform
import SFTDimension.TraceBudgetOrder

/-! Retain the exact selected trace and its realized
free mark from the virtual stabilized board, through actual paid and
supplier chart descent. The chosen old-cap Data are inputs. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle Rectangle.Positive CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra HubChart AnalyticSpare AnalyticSpareBounds
open HubChart.SharedPreparation Supply
open AnalyticJointError WeightedSmallControl WeightedLoopCorrection
open LayerSymbol LayerSymbol.Laws ActiveBoard StabilizedPaidShape
open Whitehead PresentationModel MergeRouteAction WeightedTableDet
open WeightedPresentation FreePolynomialMatrix MarkedQuotientPadding
open MarkedQuotientComposition MarkedRouteDescent MarkedCyclePadding PlaqueAction
noncomputable section
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {c E N h C : Nat} {X : State c} {o : Fin c} {D W : Fin X.rank→Nat}
 {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}
 {r : {x : K // 0≤x}} {s M S x a b e y T δ ε : K}

theorem SmallWitness.compile_virtual_marked
    (L : SmallWitness X o D W E 10 N r.val s M S x a b e y)
    (R : SmallWitness (State.retable X Y good finite) o D W E 10 N r.val s M S x a b e y)
    (U : Family) (l : Nat) (hc : 5≤c)
    (separate : U.D<l) (link : 0<U.A l) (distributor : 0<U.A (l+1)) (twins : 7≤U.A (l+2))
    (retained : 0<U.A (l+3))
    (menu : ∀j,0<j→j≤l+3→(U.A j:Int)≤L.P.table ⟨L.paidHub,L.paidHub,j-1⟩ ∧
      (U.A j:Int)≤R.P.table ⟨R.paidHub,R.paidHub,j-1⟩)
    {u0 : K} (scale : r.val=s*u0) (sp : 0<s) (ss : s≤1) (up : 0≤u0) (us : u0≤1)
    (radius : r.val=(U.v:K)/(U.u:K))
    (mp : 0≤M) (Sp : 0≤S) (xp : 0≤x) (ap : 0≤a) (bp : 0≤b) (ep : 0≤e) (yp : 0≤y)
    (B0 : K) (B0b : paidNormBudget 10 r.val M S x a b e y≤B0)
    (hh : 0<h) (offset : max E (l+2)≤C)
    (duration : ∀ j,j≤l+max E l+2→U.threshold 1 0 j<h)
    (bound : ∃ k,∀ j,W j≤k)
    (data : WeightedSmallControl.Data (r:=r) L.paidWeight T δ)
    (εp : 0≤ε)
    (u v : AnalyticMatrix.Unit K (quad X.rank+6) r)
    (t : ScaledAnalyticTrace (ActiveBoard.pad (inc (leQuad6 X.rank)) (logicalPresentation L.P.old))
      (ActiveBoard.pad (inc (leQuad6 X.rank)) (logicalPresentation R.P.old)) (sixWeights W) ((h+C)+(h+C)) ε u v)
    (target : presentation (ActiveBoard.pad (inc (leQuad6 X.rank)) (logicalPresentation L.P.old)) u v =
      ActiveBoard.pad (inc (leQuad6 X.rank)) (logicalPresentation R.P.old))
    (DA : MergeRouteAction.Data (lab L.P.old)) (DB : MergeRouteAction.Data (lab R.P.old)) :
    let PS:=paidInventory 10 S
    let B:=1+1+PS
    let cn:=B0
    let J:=supplierChartBudget 10 M S
    let γ:=coefficient T δ 6
    let err:=B*ε*B+(γ+γ+T*γ*γ)*(cn+B*ε*B*T)
    B*r.val^((h+C)+(h+C))≤coefficient T δ 1 →
    advanceN (J*cn*J) (weightSum r.val (Flexible.liftedWeight 5 L.paidWeight))
      ((J+J)*r.val^(h+C)) (J*(err+err)*J) 4≤r.val^C →
    ∃ (g : BlockIso DA.graph DB.graph) (G : Hom (Free (rank X.rank 10)) (Free (rank X.rank 10))),
      readK (K:=K) G=ActiveBoard.pad (embed (X.hub o)) u.f ∧
      Carries ((quotientMap DA).comp (project (inc (old_le X.rank 10))))
        ((quotientMap DB).comp (project (inc (old_le X.rank 10))))
        (dimHom (canonical g) (canonical_morphism g)) G := by
  intro PS B cn J γ err small budget
  have Sp' : 0≤PS := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg Sp
  have r1 : r.val≤1 := by have := data.rl; grind
  have ordinary : ∀j : Fin X.rank,j.val<c→W j=0 := L.jet.ordinary
  have hz : W (X.hub o)=0 := ordinary _ o.isLt
  have cb := R.actual_uniform_bounds r.property r1 mp Sp xp ap bp ep yp
  have cn1 : 1≤cn := IsPreorder.le_trans _ _ _ cb.1 B0b
  have cn0 : 0≤cn := by grind
  obtain ⟨trace,eq⟩ := place_trace_six (X.hub o) W hz εp L.P.old R.P.old t target
  have chartSmall : (1+1+PS)*r.val^((h+C)+(h+C))≤coefficient T δ 1 := small
  obtain ⟨trace',eq'⟩ := L.P.transport_pair (h:=h+C) R.P r1 Sp' L.weight_budget ordinary
    (by omega) hz bound εp cn0 chartSmall data cb.2.2.2 (norm_mono cb.2.1 B0b)
    (cb.2.2.1.mono_generic (fun _=>power_nonneg r.property _) B0b) _ _ trace eq
  -- The remaining steps use the same common supplier frame, not
  -- an arbitrary pre-existing conjugacy of the endpoints.
  have ne : 0≤err := by
    unfold err B
    have g0:=coefficient_nonneg data.tp (show 0≤δ by have := data.dp; grind) 6
    have h0 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤1+1+PS by grind) εp) (show 0≤1+1+PS by grind)
    have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0≤T by have := data.tp; grind) g0) g0
    have h2 := OrderedRing.mul_nonneg h0 (show 0≤T by have := data.tp; grind)
    have h3 := OrderedRing.mul_nonneg (show 0≤γ+γ+T*γ*γ by grind) (show 0≤cn+(1+1+PS)*ε*(1+1+PS)*T by grind)
    grind
  let q:=rank X.rank 10
  let le:=Nat.le_trans X.core (old_le X.rank 10)
  let marks:=ordinaryMarks hc le o
  let mi:=ordinaryMarks_inj hc le o
  let mn:=ordinaryMarks_ne hc le o
  let P:=L.supplierPlan marks mi mn U l
  let w:=Flexible.liftedWeight 5 L.paidWeight
  obtain ⟨hp,hq,frame,_,_⟩ := L.paired_supplier_frame R hc U l U.A rfl separate link distributor twins retained menu
    scale sp ss up us mp Sp xp ap bp ep yp
  have jp : 0≤J := supplierChartBudget_nonneg 10 M S mp Sp
  have jcn := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg jp cn0) jp
  have radius' : r.val=supplyFieldWeight (K:=K) P.layout := radius
  have fb : J*paidNormBudget 10 r.val M S x a b e y*J≤J*cn*J :=
    OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_left B0b jp) jp
  have frame' : (P.chart hp).ScaledFrame w (supplyFieldWeight (K:=K) P.layout) J (J*cn*J)
      (sub I (adjacency (RankTiling.pad L.P.table (Canonical.rank q 5)))) := by rw [←radius']; exact frame.mono_norm r.property fb
  have budget' : (P.chart hp).scaledEnvelope (supplyFieldWeight (K:=K) P.layout) J (J*cn*J) (err+err) w (h+C)≤
      (supplyFieldWeight (K:=K) P.layout)^C := by rw [←radius']; exact budget
  let v' := ordinaryMarks hc X.core o 0
  have vne : v'≠X.hub o := ordinaryMarks_ne hc X.core o 0
  let LA := finiteData L.P.table L.P.targetFinite
  let LB := finiteData R.P.table R.P.targetFinite
  have covA := paidCover L.P v' vne LA
  have covB := paidCover R.P v' vne LB
  obtain ⟨g,G,hG,action⟩ := Flexible.compile_paid_table_marked L.paidHub marks mi mn U l E L.paidWeight L.P.table R.P.table
    J (J*cn*J) err _ _ trace' eq' jp jcn ne hh offset duration LA LB covA covB radius' hp hq frame' budget'
  let P0:=leftChart (X.hub o) E W r r1 Sp' L.weight_budget
  obtain ⟨α,af,ag⟩ := actual_paid_entrance L.P r1 Sp' L.weight_budget bound DA LA (oldCover L.P v' vne DA)
  obtain ⟨β,bf,bg⟩ := actual_paid_entrance R.P r1 Sp' L.weight_budget bound DB LB (oldCover R.P v' vne DB)
  have mark : readK (K:=K) G=
      compose (readK β.auto.f) (compose (ActiveBoard.pad (embed (X.hub o)) u.f) (readK α.auto.g)) := by
    rw [bf,ag]
    change readK (K:=K) G=compose P0.f (compose (ActiveBoard.pad (embed (X.hub o)) u.f) P0.g)
    change readK (K:=K) G=compose (compose P0.f (ActiveBoard.pad (embed (X.hub o)) u.f)) P0.g at hG
    rw [mul_assocM] at hG
    exact hG
  exact ⟨α.code.thenIso (g.thenIso β.code.flip),pullback α β G,
    pullback_read α β G _ mark,pullback_carries α β g G action⟩

#print axioms SmallWitness.compile_virtual_marked
end
end SFTDimension.PrepaidPorts.Board

import SFTDimension.PaidTraceTransport
import SFTDimension.PaidAnalyticChart
import SFTDimension.PaidTraceCompiler

/-! The exact virtual trace on the literal padded old presentation
transports to the two real paid tables. All chart hypotheses are
discharged by the common construction and its finite inventory. -/
namespace SFTDimension.PrepaidPorts.Board
open Rectangle CoreSchedule IsolateShort RankTiling HubPaddingSupply MarkedBorder
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open IntegralRounding (sum sum_zero sum_add sum_pick magnitude power_nonneg)
open ReturnPathMass hiding Path
open RankFreeCapNorm WeightFilteredAlgebra HubChart AnalyticSpare AnalyticSpareBounds
open AnalyticJointError WeightedSmallControl WeightedLoopCorrection
open LayerSymbol LayerSymbol.Laws
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {c E m N h : Nat} {X : State c} {o : Fin c} {W : Fin X.rank→Nat}
 {Y : Counts X.rank} {good : Good Y} {finite : IsolateShort.FiniteTable Y}
 {r : {x : K // 0≤x}} {T δ S e B : K}

theorem Prepared.transport_pair (p : Prepared X o W E m N)
    (q : Prepared (State.retable X Y good finite) o W E m N)
    (r1 : r.val≤1) (Sp : 0≤S)
    (sw : sum (rank X.rank m) (fun j=>r.val^weights (X.hub o) W j)≤S)
    (ordinary : ∀j : Fin X.rank, j.val<c→W j=0)
    (hc : 4≤c) (hz : W (X.hub o)=0)
    (bound : ∃ k,∀ j,W j≤k)
    (ep : 0≤e) (bp : 0≤B)
    (small : (1+1+S)*r.val^(h+h)≤coefficient T δ 1)
    (D : Data (r:=r) (weights (m:=m) (X.hub o) W) T δ)
    (a : WA (weights (m:=m) (X.hub o) W) (logicalPresentation (K:=K) q.table))
    (nb : NormBound r.val B (logicalPresentation (K:=K) q.table))
    (wb : RightWeightBound r.val B (fun j=>r.val^weights (m:=m) (X.hub o) W j)
      (logicalPresentation (K:=K) q.table))
    (u v : AnalyticMatrix.Unit K (rank X.rank m) r)
    (t : ScaledAnalyticTrace
      (logicalPresentation (RankTiling.pad p.old (rank X.rank m)))
      (logicalPresentation (RankTiling.pad q.old (rank X.rank m)))
      (weights (m:=m) (X.hub o) W) (h+h) e u v)
    (target : presentation (logicalPresentation (RankTiling.pad p.old (rank X.rank m))) u v =
      logicalPresentation (RankTiling.pad q.old (rank X.rank m))) :
    let P := leftChart (X.hub o) E W r r1 Sp sw
    let Q := rightChart (m:=m) (X.hub o) E r r1
    let b := 1+1+S
    let e' := b*e*b
    let γ := coefficient T δ 6
    let err := e'+(γ+γ+T*γ*γ)*(B+e'*T)
    ScaledAnalyticTrace (logicalPresentation (K:=K) p.table) (logicalPresentation q.table)
      (weights (m:=m) (X.hub o) W) h err (P*u*P⁻¹) (Q*v*Q⁻¹) ∧
    presentation (logicalPresentation (K:=K) p.table) (P*u*P⁻¹) (Q*v*Q⁻¹)=logicalPresentation q.table := by
  intro P Q b e' γ err
  have ea := p.chart_transport r r1 Sp sw
  have eb := q.chart_transport r r1 Sp sw
  obtain ⟨k,bk⟩:=bound
  have pos : 0≤b := by unfold b; grind
  have lp := leftChart_poly (m:=m) (X.hub o) E W r1 Sp sw k bk
  have rp := rightChart_poly (m:=m) (X.hub o) E r1
  have lw := leftChart_WA (m:=m) (X.hub o) E W r1 Sp sw
  have rw' := rightChart_WA (m:=m) (X.hub o) E W r1 hz
  have ln := leftChart_norm (m:=m) (X.hub o) E W r1 Sp sw
  have rn := rightChart_norm (m:=m) (X.hub o) E r1 Sp
  have lwt := leftChart_weight (m:=m) (X.hub o) E W r1 Sp sw hz
  have rwt := rightChart_weight (m:=m) (X.hub o) E W r1 Sp sw hz
  have spare (i j : Fin (rank X.rank m)) := untouched_spare (m:=m) (X.hub o) E W r1 Sp sw hc X.core ordinary i j
  have ls (i j : Fin (rank X.rank m)) (_ : i≠j) : ∃ s,weights (m:=m) (X.hub o) W s=0 ∧ FixSlot P s ∧ i≠s ∧ s≠j := by
    obtain ⟨s,w,ls,rs,is,sj⟩ := spare i j
    exact ⟨s,w,ls,is,sj⟩
  have rs (i j : Fin (rank X.rank m)) (_ : i≠j) : ∃ s,weights (m:=m) (X.hub o) W s=0 ∧ FixSlot Q s ∧ i≠s ∧ s≠j := by
    obtain ⟨s,w,ls,rs,is,sj⟩ := spare i j
    exact ⟨s,w,rs,is,sj⟩
  rw [eb] at a nb wb
  -- The common chart identifies both endpoint matrices literally.
  rw [ea,eb]
  constructor
  · exact PaidTraceTransport.transport D pos bp ep small _ _ P Q lp rp lw.2 rw'.2 ln.1 rn.1 lwt.2 rwt.2 ls rs a nb wb t
  · rw [←presentation_mul,Laws.assoc (P*u) P⁻¹ P,Laws.assoc (Q*v) Q⁻¹ Q,
      left_inv,left_inv,Laws.mul_one,Laws.mul_one,presentation_mul,target]
    rfl

#print axioms Prepared.transport_pair
end SFTDimension.PrepaidPorts.Board

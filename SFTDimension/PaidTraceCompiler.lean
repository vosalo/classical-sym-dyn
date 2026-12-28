import SFTDimension.PaidTraceEmbedding
import SFTDimension.PaidSupplierPair
import SFTDimension.SeedScaledTrace

/-! A trace on the actual paid table compiles through a single common
supplier plan. The frame on the target is exactly the same chart as
on the source, not a second unrelated change of coordinates. -/
namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard RankFreeCapNorm RankFreeDiscountNorm AnalyticJointError
open ReturnPathMass hiding Path
open HubPaddingSupply MarkedBorder
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d n h C : Nat} {r : {x : K // 0≤x}}

namespace Plan
variable (P : Plan d) {A B : Counts d}

theorem common_frame (p : P.Budget A) (q : P.Budget B) (X : M Int d) :
    (P.chart p).frame X=(P.chart q).frame X := by
  unfold ProtectedHub.frame ProtectedHub.Pleft ProtectedHub.PrightInv ProtectedHub.KL ProtectedHub.TR
  rw [P.same_D (A:=A) (B:=B)]
  rfl

theorem source_frame (p : P.Budget A) :
    (P.chart p).frame (sub I (adjacency A))=(P.chart p).physical := by
  have co : P.L.coarse (adjacency (P.assign A))=adjacency A := by
    rw [coarse_adjacency P.L (P.assign_good p)]
    exact congrArg adjacency (P.coarse_eq p)
  rw [←co,(P.chart p).frame_start]

/-- The actual graph compiler, now with automatic common chart,
supplier row, equal mark rows and finite polynomial departure data.
Only the supplied exact trace and explicit quantitative budget remain
analytic premises. -/
theorem conjugate_trace (p : P.Budget A) (q : P.Budget B)
    {i j : Nat} {U : Mat i i} {W : Mat j j} {ui : i≤d} {wj : j≤d}
    {F G : M Int n} {b c E : K} {u v : Unit K n r}
    (f : Fin n→Fin d) (inj : Function.Injective f) (act : ∀ i,P.T.Active (f i))
    (w : Fin d→Nat)
    (radius : r.val=supplyFieldWeight (K:=K) P.layout)
    (src : Move (Rectangle.unit U ui) (lab A))
    (dst : Move (Rectangle.unit W wj) (lab B))
    (start : reflectedPad f F=sub I (adjacency A))
    (finish : reflectedPad f G=sub I (adjacency B))
    (t : ScaledAnalyticTrace (castMatrix (K:=K) F) (castMatrix G) (fun j=>w (f j)) (h+C) E u v)
    (target : presentation (castMatrix F) u v=castMatrix G)
    (data : (P.chart p).ScaledFrame w (supplyFieldWeight (K:=K) P.layout) b c (sub I (adjacency A)))
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤E)
    (entrance : ∀ p q : Fin 4,P.entrance (P.marks p)=P.entrance (P.marks q))
    (offset : ∀i,P.layout.seed i≤w i+C)
    (localBound : ∀j,P.F.threshold 1 0 (P.layout.duration j)<h)
    (hh : 0<h)
    (budget : (P.chart p).scaledEnvelope (supplyFieldWeight (K:=K) P.layout) b c (E+E) w (h+C)≤
      (supplyFieldWeight (K:=K) P.layout)^C) :
    Topology.Conjugate U W := by
  have sh : Move (Rectangle.unit U ui) (lab (P.layout.old (P.assign A))) := by rw [P.coarse_eq p];exact src
  have dh : Move (Rectangle.unit W wj) (lab (P.layout.old (P.assign B))) := by rw [P.coarse_eq q];exact dst
  apply (P.chart p).scaled_analytic_conjugate P.layout f inj act radius sh dh (P.reserves p) (P.reserves q) rfl
  · rw [start,P.actual_frame p]
  · rw [finish,P.common_frame p q,P.actual_frame q]
  · exact t
  · exact target
  · rw [start]; exact data
  · exact bp
  · exact cp
  · exact ep
  · exact assigned_polynomial P.L P.layout rfl (P.reserves p) (fun i j k e=>P.assign_newTarget p i j k e)
  · unfold SupplierRow
    rw [start,P.source_frame p]
  · exact P.same_supplier_marks
  · exact fun a b=>P.same_distributor_marks a b (entrance a b)
  · exact offset
  · exact localBound
  · exact hh
  · exact budget

#print axioms common_frame
#print axioms conjugate_trace
end Plan
end SFTDimension.HubChart.SharedPreparation

namespace SFTDimension.HubChart.SharedPreparation.Flexible
open Rectangle Rectangle.Positive
open Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard RankFreeCapNorm RankFreeDiscountNorm AnalyticJointError
open ReturnPathMass hiding Path
open HubPaddingSupply MarkedBorder Supply
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {n h C : Nat} {r : {x : K // 0≤x}}

theorem cast_logical_count (A : Counts n) :
    castMatrix (K:=K) (logicalPresentation (K:=Int) A)=logicalPresentation (K:=K) A := by
  unfold logicalPresentation
  rw [cast_sub,cast_I]
  have t : castMatrix (K:=K) (fun i j=>fullAdj (K:=Int) A j i)=fun i j=>fullAdj (K:=K) A j i := by
    funext i j k
    cases k with
    | zero=>exact Ring.intCast_zero
    | succ k=>rfl
  rw [t]

theorem reflectedPad_count {d : Nat} (le : n≤d) (A : Counts n) :
    reflectedPad (inc le) (logicalPresentation (K:=Int) A)=sub I (adjacency (RankTiling.pad A d)) := by
  unfold reflectedPad
  rw [←PaidTraceEmbedding.logical_pad le A]
  funext i j k
  unfold transM logicalPresentation sub add neg I identity
  cases k <;> simp [fullAdj,selectedAdj,adjacency,eq_comm]

/-- End-to-end time-one compiler for any exact trace on the actual paid
board. The supplier chart adds only nine fixed physical coordinates.
All comparisons use the same integer counts, not arbitrary marked
period correspondences or an abstract conjugacy. -/
theorem compile_paid (o : Fin n) (m : Fin 4→Fin n) (mi : Function.Injective m)
    (mn : ∀j,m j≠o) (U : Family) (l E : Nat) (D : Fin n→Nat)
    (A B : Counts n) (b c err : K) (u v : Unit K n r)
    {i j : Nat} {X : Mat i i} {Y : Mat j j} {ui : i≤Canonical.rank n 5} {yj : j≤Canonical.rank n 5}
    (src : Move (Rectangle.unit X ui) (lab (RankTiling.pad A (Canonical.rank n 5))))
    (dst : Move (Rectangle.unit Y yj) (lab (RankTiling.pad B (Canonical.rank n 5))))
    (t : ScaledAnalyticTrace (logicalPresentation (K:=K) A) (logicalPresentation B) D (h+C) err u v)
    (target : presentation (logicalPresentation (K:=K) A) u v=logicalPresentation B)
    (bp : 0≤b) (cp : 0≤c) (ep : 0≤err)
    (hh : 0<h)
    (offset : max E (l+2)≤C)
    (duration : ∀j,j≤l+max E l+2→U.threshold 1 0 j<h) :
    let P:=plan o 5 m mi mn U (l-1) l (l+1) (l+2) (fun _=>E) (fun i=>E+D i)
    let w:=liftedWeight 5 D
    let A':=RankTiling.pad A (Canonical.rank n 5)
    let B':=RankTiling.pad B (Canonical.rank n 5)
    r.val=supplyFieldWeight (K:=K) P.layout →
    ∀ (hp : P.Budget A') (_hq : P.Budget B'),
      (P.chart hp).ScaledFrame w (supplyFieldWeight (K:=K) P.layout) b c (sub I (adjacency A')) →
      (P.chart hp).scaledEnvelope (supplyFieldWeight (K:=K) P.layout) b c (err+err) w (h+C)≤
        (supplyFieldWeight (K:=K) P.layout)^C →
      Topology.Conjugate X Y := by
  intro P w A' B' radius hp hq frame budget
  have le : n≤Canonical.rank n 5 := by unfold Canonical.rank; omega
  have weights : ∀j : Fin n, w (inc le j)=D j := by
    intro j
    simp [w,liftedWeight,Canonical.liftTag,inc,j.isLt]
  have weights' : (fun j=>w (inc le j))=D := funext weights
  apply P.conjugate_trace hp hq (F:=logicalPresentation (K:=Int) A) (G:=logicalPresentation (K:=Int) B)
    (inc le) (RankTiling.inc_inj le) (w:=w) (r:=r) (u:=u) (v:=v) (E:=err) (b:=b) (c:=c)
  · intro j; left
    change decide ((inc le j).val<n)=true
    exact decide_eq_true j.isLt
  · exact radius
  · exact src
  · exact dst
  · exact reflectedPad_count le A
  · exact reflectedPad_count le B
  · rw [cast_logical_count,cast_logical_count,weights']; exact t
  · rw [cast_logical_count,cast_logical_count]; exact target
  · exact frame
  · exact bp
  · exact cp
  · exact ep
  · intro a b
    change Canonical.liftTag n 5 (fun _=>E) (inc le (m a)) =
      Canonical.liftTag n 5 (fun _=>E) (inc le (m b))
    simp [Canonical.liftTag,inc,(m a).isLt,(m b).isLt]
  · intro j
    have q:=plan_seed_bound o 5 m mi mn U l E D w weights j
    change P.actualSeed j≤w j+C
    exact Nat.le_trans q (Nat.add_le_add_left offset _)
  · intro j
    exact duration _ (plan_duration_bound o 5 m mi mn U l E D j)
  · exact hh
  · exact budget

#print axioms compile_paid
end SFTDimension.HubChart.SharedPreparation.Flexible

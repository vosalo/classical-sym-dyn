import SFTDimension.PaidTraceCompiler

/-! The final compiler on actual weighted tables. Unlike the previous
unit-matrix endpoint statement, this does not ask a prepared tiling
isomorphism to have an additional `Move` certificate. -/
namespace SFTDimension.HubChart
open Lean.Grind Semiring Std SeriesInverse SeriesDeterminant AnalyticMatrix AnalyticSpare
open IntegralRounding (sum sum_zero sum_add sum_pick power_nonneg)
open Rectangle Rectangle.Positive RankFreeCapNorm RankFreeDiscountNorm
open RankFreeEntryDet RankFreeReferenceAdjugate AnalyticSpareBounds
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {d h C : Nat} {b c e : K} {w : Fin d→Nat}
variable {L : CopyLayout d} {T : Twins L} {V : M Int d} (H : ProtectedHub L T V)

theorem ProtectedHub.scaled_compile_iso (J : Layout d) {R Q : Counts d}
    {A B : M Int d} {l : List (M Int d)}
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
    Nonempty (RankTiling.Iso (lab (J.old R)) (lab (J.old Q))) := by
  have rp := Preorder.le_of_lt (supplyFieldWeight_pos (K:=K) J)
  have r1 := Preorder.le_of_lt (supplyFieldWeight_lt (K:=K) J)
  obtain ⟨t,path,_,close⟩ := H.lift_scaled_route route data rp r1 bp cp ep poly supplier sameS sameR near
  rw [hs,start,finish] at path
  have p := path.offset_field_shifted_chain (K:=K) J (by omega) r q w offset localBound
    (fun Z hz=>by rw [←start]; exact (close Z hz).delayed)
    (fun Z hz=>by rw [←start]; exact (close Z hz).discount.mono rp budget)
  obtain ⟨f⟩ := (r.move.trans ((Move.rect p).trans q.move.back)).sound
  exact ⟨RankTiling.Iso.ofSame f⟩

#print axioms ProtectedHub.scaled_compile_iso
end SFTDimension.HubChart

namespace SFTDimension.HubChart.SharedPreparation
open Rectangle Rectangle.Positive Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard RankFreeCapNorm RankFreeDiscountNorm AnalyticJointError
open ReturnPathMass hiding Path
open HubPaddingSupply MarkedBorder
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {d n h C : Nat} {r : {x : K // 0≤x}}
namespace Plan
variable (P : Plan d) {A B : Counts d}

theorem compile_trace_iso (p : P.Budget A) (q : P.Budget B)
    {F G : M Int n} {b c E : K} {u v : Unit K n r}
    (f : Fin n→Fin d) (inj : Function.Injective f) (act : ∀ i,P.T.Active (f i))
    (w : Fin d→Nat)
    (radius : r.val=supplyFieldWeight (K:=K) P.layout)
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
    Nonempty (RankTiling.Iso (lab A) (lab B)) := by
  obtain ⟨l,path,near⟩ := (P.chart p).embedded_scaled_endpoint f inj act ep t target
  rw [radius] at near
  have iso := (P.chart p).scaled_compile_iso P.layout (P.reserves p) (P.reserves q) rfl
     (by rw [start,P.actual_frame p]) (by rw [finish,P.common_frame p q,P.actual_frame q]) path
     (by rw [start]; exact data) bp cp (by grind : 0≤E+E)
     (assigned_polynomial P.L P.layout rfl (P.reserves p) (fun i j k e=>P.assign_newTarget p i j k e))
     (by unfold SupplierRow; rw [start,P.source_frame p]) P.same_supplier_marks
     (fun a b=>P.same_distributor_marks a b (entrance a b)) near offset localBound hh budget
  rw [P.coarse_eq p,P.coarse_eq q] at iso
  exact iso

#print axioms compile_trace_iso
end Plan
end SFTDimension.HubChart.SharedPreparation

namespace SFTDimension.HubChart.SharedPreparation.Flexible
open Rectangle Rectangle.Positive Lean.Grind Semiring Std AnalyticMatrix SeriesInverse SeriesDeterminant
open ActiveBoard RankFreeCapNorm RankFreeDiscountNorm AnalyticJointError
open ReturnPathMass hiding Path
open HubPaddingSupply MarkedBorder Supply
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
 {n h C : Nat} {r : {x : K // 0≤x}}

theorem compile_paid_table_iso (o : Fin n) (m : Fin 4→Fin n) (mi : Function.Injective m)
    (mn : ∀j,m j≠o) (U : Family) (l E : Nat) (D : Fin n→Nat)
    (A B : Counts n) (b c err : K) (u v : Unit K n r)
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
      Nonempty (RankTiling.Iso (lab A) (lab B)) := by
  intro P w A' B' radius hp hq frame budget
  have le : n≤Canonical.rank n 5 := by unfold Canonical.rank; omega
  have weights : ∀j : Fin n, w (inc le j)=D j := by
    intro j
    simp [w,liftedWeight,Canonical.liftTag,inc,j.isLt]
  have weights' : (fun j=>w (inc le j))=D := funext weights
  have trace : ScaledAnalyticTrace (castMatrix (K:=K) (logicalPresentation (K:=Int) A))
      (castMatrix (logicalPresentation (K:=Int) B)) (fun j=>w (inc le j)) (h+C) err u v := by
    rw [cast_logical_count,cast_logical_count,weights']; exact t
  have eq : presentation (castMatrix (K:=K) (logicalPresentation (K:=Int) A)) u v =
      castMatrix (logicalPresentation (K:=Int) B) := by rw [cast_logical_count,cast_logical_count]; exact target
  have active (j : Fin n) : P.T.Active (inc le j) := by
    left; change decide ((inc le j).val<n)=true; exact decide_eq_true j.isLt
  have entr (a b : Fin 4) : P.entrance (P.marks a)=P.entrance (P.marks b) := by
    change Canonical.liftTag n 5 (fun _=>E) (inc le (m a))=Canonical.liftTag n 5 (fun _=>E) (inc le (m b))
    simp [Canonical.liftTag,inc,(m a).isLt,(m b).isLt]
  have off (j : Fin (Canonical.rank n 5)) : P.layout.seed j≤w j+C := by
    have q:=plan_seed_bound o 5 m mi mn U l E D w weights j
    change P.actualSeed j≤w j+C
    exact Nat.le_trans q (Nat.add_le_add_left offset _)
  have localBound (j : Fin (Canonical.rank n 5)) : U.threshold 1 0 (P.layout.duration j)<h :=
    duration _ (plan_duration_bound o 5 m mi mn U l E D j)
  obtain ⟨g⟩ := P.compile_trace_iso hp hq (inc le) (RankTiling.inc_inj le) active w radius
    (reflectedPad_count le A) (reflectedPad_count le B) trace eq frame bp cp ep entr off localBound hh budget
  exact ⟨(RankTiling.padding (A:=A) le).comp (g.comp (RankTiling.padding (A:=B) le).flip)⟩

#print axioms compile_paid_table_iso
end SFTDimension.HubChart.SharedPreparation.Flexible

namespace SFTDimension.RankTiling
open Rectangle Bipartite
variable {d e D E : Nat} {A : Mat d d} {B : Mat e e} {u : d≤D} {v : e≤E}

noncomputable def actUnit (f : Iso (Rectangle.unit A u) (Rectangle.unit B v)) (x : Point A) :=
  read (f.good (tiled x u))

theorem actUnit_graph (f : Iso (Rectangle.unit A u) (Rectangle.unit B v)) (x : Point A) :
    Rectangle.graph (actUnit f x)=f.act (Rectangle.graph x) := read_spec _

theorem actUnit_local (f : Iso (Rectangle.unit A u) (Rectangle.unit B v)) : Local f.m (actUnit f) := by
  intro x y i j h
  have a : ∀ k : Int, -(f.m:Int)≤k→k≤f.m→∀ x',Rectangle.graph x (i+k) x'↔Rectangle.graph y (j+k) x' := by
    intro k l r x'
    unfold Rectangle.graph; rw [h k l r]
  have g := f.forward _ _ i j a ((actUnit f y).word j)
  rw [←actUnit_graph,←actUnit_graph] at g
  exact g.mpr rfl

/-- Source and target unit subdivisions need not have the same rank.
The original shift, not a rescaled time map, is conjugated. -/
noncomputable def unitBlock (f : Iso (Rectangle.unit A u) (Rectangle.unit B v)) : BlockIso A B where
  act := actUnit f
  inv := actUnit f.flip
  left x := by
    apply Rectangle.graph_inj
    rw [actUnit_graph,actUnit_graph]
    exact f.left (tiled x u)
  right y := by
    apply Rectangle.graph_inj
    rw [actUnit_graph,actUnit_graph]
    exact f.right (tiled y v)
  m := f.m
  n := f.n
  forward := actUnit_local f
  backward := actUnit_local f.flip

#print axioms unitBlock
end SFTDimension.RankTiling
